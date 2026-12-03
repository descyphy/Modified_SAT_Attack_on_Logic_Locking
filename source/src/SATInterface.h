#ifndef _SATINTERFACE_H_DEFINED_
#define _SATINTERFACE_H_DEFINED_

#include <stdint.h>
#include <stdio.h>
#include <chrono>
#include <cstdlib>
#include <vector>
#include "lglib.h"
#include <cmsat/Solver.h>

namespace sat_n
{
    class TraceWriter {
        FILE* stream;

    public:
        TraceWriter();
        ~TraceWriter();
        bool enabled() const { return stream != NULL; }
        void variable(int var);
        void freeze(int lit);

        template <class Lits>
        void clause(const Lits& lits) {
            if (!stream) return;
            fprintf(stream, "C %u", (unsigned)lits.size());
            for (unsigned i = 0; i != lits.size(); ++i) {
                const int lit = (int)lits[i].var() + 1;
                fprintf(stream, " %d", lits[i].sign() ? -lit : lit);
            }
            fputc('\n', stream);
        }

        template <class Lits>
        void solve(const Lits& assumptions, const char* result,
                   long long elapsedNs, int64_t decisions) {
            if (!stream) return;
            fprintf(stream, "Q %u", (unsigned)assumptions.size());
            for (unsigned i = 0; i != assumptions.size(); ++i) {
                const int lit = (int)assumptions[i].var() + 1;
                fprintf(stream, " %d", assumptions[i].sign() ? -lit : lit);
            }
            fprintf(stream, " %s %lld %lld\n", result, elapsedNs,
                    (long long)decisions);
            fflush(stream);
        }
    };

//#define CMSAT
#ifdef CMSAT
    typedef CMSat::Var Var;
    typedef CMSat::Lit Lit;
    typedef CMSat::lbool lbool;
    typedef CMSat::vec<Lit> vec_lit_t;
    const CMSat::lbool l_True = CMSat::l_True;
    const CMSat::lbool l_False = CMSat::l_False;
    const CMSat::lbool l_Undef = CMSat::l_Undef;

    inline Lit mkLit(Var vi) { 
        return CMSat::Lit(vi, false);
    }

    inline Var var(Lit l) {
        return l.var();
    }

    inline bool sign(Lit l) {
        return l.sign();
    }

    inline uint32_t toInt(Lit l) {
        return l.toInt();
    }

    //stupid sentinel function, I added to check if lingeling was being compiled.
    //inline void dostuff() {
    //    LGL* lgl = lglinit();
    //    lglrelease(lgl);
    //}

    class Solver {
        CMSat::Solver S;
        TraceWriter trace;

        static const char* resultName(lbool result) {
            if (result == l_True) return "sat";
            if (result == l_False) return "unsat";
            return "unknown";
        }

        lbool solveWithAssumptions(const vec_lit_t& assumptions) {
            if (!trace.enabled()) return S.solve(assumptions);
            const std::chrono::steady_clock::time_point start =
                std::chrono::steady_clock::now();
            lbool result = S.solve(assumptions);
            const long long elapsed = std::chrono::duration_cast<
                std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start).count();
            trace.solve(assumptions, resultName(result), elapsed, S.getNumDecisions());
            return result;
        }

        static bool definiteResult(lbool result) {
            if (!result.isDef()) {
                assert(false);
                return false;
            }
            return result.getBool();
        }

    public:
        Solver() {}
        ~Solver() {}

        Var newVar() { Var v = S.newVar(); trace.variable(v); return v; }
        int nVars() const { return S.nVars(); }
        int nClauses() const { return S.nClauses(); }

        // freeze a single literal.
        void freeze(Lit l) { trace.freeze(sign(l) ? -((int)var(l) + 1) : (int)var(l) + 1); }
        // freeze a vector of literals.
        void freeze(const std::vector<Lit>& ys) {
            for (unsigned i = 0; i != ys.size(); ++i) freeze(ys[i]);
        }
        
        bool addClause(const vec_lit_t& ps) {
            vec_lit_t ps_copy(ps);
            bool result = S.addClause(ps_copy);
            trace.clause(ps);
            return result;
        }
        bool addClause(Lit x) { 
            vec_lit_t vs;
            vs.push(x);
            return addClause(vs);
        }
        bool addClause(Lit x, Lit y) { 
            vec_lit_t vs;
            vs.push(x);
            vs.push(y);
            return addClause(vs);
        }
        bool addClause(Lit x, Lit y, Lit z) {
            vec_lit_t vs;
            vs.push(x);
            vs.push(y);
            vs.push(z);
            return addClause(vs);
        }

        lbool modelValue(Lit x) const {
            return S.modelValue(x);
        }
        lbool modelValue(Var x) const {
            return S.modelValue(mkLit(x));
        }
        lbool solveResult() {
            if (!trace.enabled()) return S.solve();
            vec_lit_t assump;
            return solveWithAssumptions(assump);
        }
        lbool solveResult(const vec_lit_t& assump) { return solveWithAssumptions(assump); }
        bool solve() { return definiteResult(solveResult()); }
        bool solve(const vec_lit_t& assump) { return definiteResult(solveResult(assump)); }
        bool solve(Lit x) { 
            vec_lit_t assump;
            assump.push(x);
            return solve(assump);
        }
        void writeCNF(const std::string& filename) {
            S.dumpOrigClauses(filename);
        }
        int64_t getNumDecisions() const {
            return S.getNumDecisions();
        }
    };
#else

    typedef CMSat::Var Var;
    typedef CMSat::Lit Lit;
    typedef CMSat::vec<Lit> vec_lit_t;

    // homemade lbool.
    struct lbool {
        enum x_t { p_True = 1, p_Undef = 0, p_False = -1 } x;
        lbool(int val) : x((x_t)val) {
            assert(x == p_True || x == p_Undef || x == p_False);
        }

        inline bool isDef() { 
            return x != p_Undef;
        }
        inline bool isUndef() {
            return x == p_Undef;
        }

        inline bool getBool() {
            assert(isDef());
            return (x == p_True);
        }

        bool operator==(const lbool& other) const {
            return x == other.x;
        }
        bool operator!=(const lbool& other) const {
            return x != other.x;
        }
    };

    extern const lbool l_True;
    extern const lbool l_False;
    extern const lbool l_Undef;

    inline Lit mkLit(Var vi) { 
        return CMSat::Lit(vi, false);
    }

    inline Var var(Lit l) {
        return l.var();
    }

    inline bool sign(Lit l) {
        return l.sign();
    }

    inline uint32_t toInt(Lit l) {
        return l.toInt();
    }

    class Solver {
        LGL* solver;
        uint32_t numVars;
        TraceWriter trace;

        static int translate(Lit l) {
            int v = (var(l) + 1);
            return sign(l) ? -v : v;
        }
        static int translate(Var v) {
            assert(v >= 0);
            return v+1;
        }
        lbool _solve(const vec_lit_t& assumptions) {
            lglsetopt(solver, "dlim", -1);
            for(unsigned i=0; i != assumptions.size(); i++) {
                lglassume(solver, translate(assumptions[i]));
            }
            int result = lglsat(solver);
            if(result == LGL_SATISFIABLE) {
                return l_True;
            } else if(result == LGL_UNSATISFIABLE) {
                return l_False;
            } else {
                return l_Undef;
            }
        }

        static const char* resultName(lbool result) {
            if (result == l_True) return "sat";
            if (result == l_False) return "unsat";
            return "unknown";
        }

        lbool solveWithAssumptions(const vec_lit_t& assumptions) {
            if (!trace.enabled()) return _solve(assumptions);
            const std::chrono::steady_clock::time_point start =
                std::chrono::steady_clock::now();
            lbool result = _solve(assumptions);
            const long long elapsed = std::chrono::duration_cast<
                std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start).count();
            trace.solve(assumptions, resultName(result), elapsed, lglgetdecs(solver));
            return result;
        }

        static bool definiteResult(lbool result) {
            if (result == l_Undef) {
                assert(false);
                return false;
            }
            return result == l_True;
        }

    public:
        // Constructor.
        Solver() { 
            solver = lglinit(); 
            numVars = 0; 
        }
        // Destrucutor.
        ~Solver() { 
            lglrelease(solver); 
        }

        // Create a new variable.
        Var newVar() { 
            // No need to create vars in lgl, just do our own bookkeeping.
            Var v = numVars;
            numVars += 1;
            trace.variable(v);
            return v;
        }
        // Number of variables created so far.
        int nVars() const { return numVars; }
        // Number of clauses added so far.
        int nClauses() const { return lglnclauses(solver); }

        // freeze a single literal.
        void freeze(Lit l) {
            lglfreeze(solver, translate(l));
            trace.freeze(translate(l));
        }

        // freeze a vector of literals.
        void freeze(const std::vector<Lit>& ys) {
            for(unsigned i=0; i != ys.size(); i++) {
                lglfreeze(solver, translate(ys[i]));
                trace.freeze(translate(ys[i]));
            }
        }

        // Add a vector of literals as a clause.
        bool addClause(const vec_lit_t& ps) {
            for(unsigned i=0; i != ps.size(); i++) {
                lgladd(solver, translate(ps[i]));
            }
            lgladd(solver, 0);
            trace.clause(ps);
            return true;
        }

        // Add a single literal as a clause.
        bool addClause(Lit x) { vec_lit_t ps; ps.push(x); return addClause(ps); }

        // Add a clause with two literals.
        bool addClause(Lit x, Lit y) { 
            vec_lit_t ps; ps.push(x); ps.push(y); return addClause(ps);
        }

        // Add a clause with three literals.
        bool addClause(Lit x, Lit y, Lit z) {
            vec_lit_t ps; ps.push(x); ps.push(y); ps.push(z); return addClause(ps);
        }

        // Return the value of a literal.
        lbool modelValue(Lit x) const {
            int v = lglderef(solver, translate(x));
            if(v == 1) return l_True;
            else if(v == -1) return l_False;
            else return l_Undef;
        }

        // Return the value of a variable.
        lbool modelValue(Var x) const {
            int v = lglderef(solver, translate(x));
            if(v == 1) return l_True;
            else if(v == -1) return l_False;
            else return l_Undef;
        }

        // Solve without any assumptions.
        lbool solveResult() { vec_lit_t assump; return solveWithAssumptions(assump); }
        lbool solveResult(const vec_lit_t& assump) { return solveWithAssumptions(assump); }
        bool solve() { return definiteResult(solveResult()); }
        bool solve(const vec_lit_t& assump) { return definiteResult(solveResult(assump)); }
        bool solve(Lit x) { 
            vec_lit_t assump; assump.push(x); return definiteResult(solveWithAssumptions(assump));
        }

        void writeCNF(const std::string& filename, const vec_lit_t& assumps);
        void writeCNF(const std::string& filename, Lit assump);
        void writeCNF(const std::string& filename);
        void writeCNF_WithAnnotation(const std::string& filename,
            const char* prefix, int *lits, size_t nlits, int n_per_line);

        int64_t getNumDecisions() const {
            return lglgetdecs(solver);
        }
    };
#endif
}

#endif
