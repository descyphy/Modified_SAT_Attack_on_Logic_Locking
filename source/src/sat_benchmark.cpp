#include "SATInterface.h"

#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using namespace sat_n;

static Lit fromDimacs(int value, int vars)
{
    if (value == 0 || value > vars || value < -vars) {
        throw std::runtime_error("literal is outside the declared variable range");
    }
    Lit lit = mkLit((Var)(value > 0 ? value - 1 : -value - 1));
    return value < 0 ? ~lit : lit;
}

static const char* resultName(lbool result)
{
    if (result == l_True) return "sat";
    if (result == l_False) return "unsat";
    return "unknown";
}

static const char* backendName()
{
#ifdef CMSAT
    return "cryptominisat";
#else
    return "lingeling";
#endif
}

int main(int argc, char* argv[])
{
    if (argc != 2) {
        std::cerr << "usage: sat-benchmark <trace.sattrace>\n";
        return 1;
    }

    try {
        std::ifstream input(argv[1]);
        std::string magic, backend, traceId;
        int version;
        if (!(input >> magic >> version >> backend >> traceId) ||
            magic != "SATTRACE" || version != 1) {
            throw std::runtime_error("invalid or unsupported trace header");
        }

        Solver solver;
        std::cout << "{\"type\":\"run\",\"backend\":\""
                  << backendName() << "\",\"trace_backend\":\""
                  << backend << "\",\"trace_id\":\"" << traceId << "\"}\n";

        std::string event;
        int queryIndex = 0;
        bool mismatch = false;
        while (input >> event) {
            if (event == "V") {
                int var;
                if (!(input >> var) || var != solver.nVars()) {
                    throw std::runtime_error("malformed or out-of-order variable record");
                }
                solver.newVar();
            } else if (event == "F") {
                int value;
                if (!(input >> value)) throw std::runtime_error("malformed freeze record");
                solver.freeze(fromDimacs(value, solver.nVars()));
            } else if (event == "C") {
                int count;
                if (!(input >> count) || count < 0) {
                    throw std::runtime_error("malformed clause record");
                }
                vec_lit_t clause;
                for (int i = 0; i != count; ++i) {
                    int value;
                    if (!(input >> value)) throw std::runtime_error("truncated clause record");
                    clause.push(fromDimacs(value, solver.nVars()));
                }
                solver.addClause(clause);
            } else if (event == "Q") {
                int count;
                if (!(input >> count) || count < 0) {
                    throw std::runtime_error("malformed query record");
                }
                vec_lit_t assumptions;
                for (int i = 0; i != count; ++i) {
                    int value;
                    if (!(input >> value)) throw std::runtime_error("truncated query record");
                    assumptions.push(fromDimacs(value, solver.nVars()));
                }
                std::string expected;
                long long ignoredElapsed;
                long long ignoredDecisions;
                if (!(input >> expected >> ignoredElapsed >> ignoredDecisions)) {
                    throw std::runtime_error("truncated query result record");
                }

                const int64_t before = solver.getNumDecisions();
                ++queryIndex;
                std::cout << "{\"type\":\"query_start\",\"index\":"
                          << queryIndex << "}\n" << std::flush;
                const std::chrono::steady_clock::time_point start =
                    std::chrono::steady_clock::now();
                const lbool actualResult = solver.solveResult(assumptions);
                const double elapsedMs = std::chrono::duration_cast<
                    std::chrono::duration<double, std::milli>>(
                        std::chrono::steady_clock::now() - start).count();
                const char* actual = resultName(actualResult);
                const bool correct = expected == actual;
                mismatch = mismatch || !correct;
                std::cout << std::fixed << std::setprecision(3)
                          << "{\"type\":\"query\",\"index\":" << queryIndex
                          << ",\"assumptions\":[";
                for (unsigned i = 0; i != assumptions.size(); ++i) {
                    if (i) std::cout << ",";
                    const int literal = (int)var(assumptions[i]) + 1;
                    std::cout << (sign(assumptions[i]) ? -literal : literal);
                }
                std::cout << "]"
                          << ",\"expected\":\"" << expected
                          << "\",\"actual\":\"" << actual
                          << "\",\"correct\":" << (correct ? "true" : "false")
                          << ",\"elapsed_ms\":" << elapsedMs
                          << ",\"decisions\":" << (solver.getNumDecisions() - before)
                          << "}\n" << std::flush;
            } else {
                throw std::runtime_error("unknown trace event: " + event);
            }
        }

        if (!input.eof()) throw std::runtime_error("failed while reading trace");
        std::cout << "{\"type\":\"summary\",\"status\":\""
                  << (mismatch ? "incorrect" : "ok")
                  << "\",\"queries\":" << queryIndex << "}\n";
        return mismatch ? 2 : 0;
    } catch (const std::exception& error) {
        std::cerr << "sat-benchmark: " << error.what() << "\n";
        return 2;
    }
}
