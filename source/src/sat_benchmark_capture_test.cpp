#include "SATInterface.h"

using namespace sat_n;

int main()
{
    Solver solver;
    const Lit x = mkLit(solver.newVar());
    const Lit y = mkLit(solver.newVar());
    solver.freeze(x);
    solver.freeze(y);
    solver.addClause(x, y);

    vec_lit_t assumptions;
    assumptions.push(~x);
    if (solver.solveResult(assumptions) != l_True) return 1;

    solver.addClause(~y);
    if (solver.solveResult(assumptions) != l_False) return 2;

    assumptions.clear();
    assumptions.push(x);
    if (solver.solveResult(assumptions) != l_True) return 3;
    return 0;
}
