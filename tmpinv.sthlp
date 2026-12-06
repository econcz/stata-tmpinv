{smcl}
{* *! version 2.1.0  05dec2026}{...}
{viewerjumpto "Syntax" "tmpinv##syntax"}{...}
{viewerjumpto "Description" "tmpinv##description"}{...}
{viewerjumpto "Methods" "tmpinv##methods"}{...}
{viewerjumpto "Postestimation" "tmpinv##postestimation"}{...}
{viewerjumpto "Remarks" "tmpinv##remarks"}{...}
{viewerjumpto "Examples" "tmpinv##examples"}{...}
{viewerjumpto "Stored results" "tmpinv##results"}{...}
{viewerjumpto "Warnings and troubleshooting" "tmpinv##warnings"}{...}
{viewerjumpto "Limitations" "tmpinv##limitations"}{...}
{viewerjumpto "What's new" "tmpinv##whatsnew"}{...}

{title:Title}
{phang}
{cmd:tmpinv} {hline 2} Tabular Matrix Problems via Pseudoinverse Estimation
(TMPinv), a two-step estimator for underdetermined, ill-posed or structurally
constrained allocation problems using least squares and convex optimization

{title:Requirements}

{phang}
Stata has no native convex optimization tools, so the estimation is performed
by the Python 3 module {bf:pytmpinv} (version {bf:5.1.0} or later, with
{bf:pyclsp} 5.1.0 or later) through Stata's Python integration. The module
can be installed from the system shell:

{phang}
{cmd:. shell pip {space 1} install {space 18}pytmpinv}{p_end}
{phang}
{cmd:. shell conda install -c ilyabolotov -y pytmpinv}{p_end}

{pstd}
Install it into the Python that Stata uses ({cmd:python query}), e.g. with
that Python's {cmd:-m pip install pytmpinv}, or in its conda environment.

{marker syntax}{...}
{title:Syntax}

{p 8 17 2}
{cmdab:tmpinv}
{help strings:{it:string}}
{ifin}
[{cmd:,} {it:options}]

{synoptset 35 tabbed}{...}
{synopthdr}
{synoptline}

{syntab:Problem definition}
{synopt :{it:string}}Model: {bf:full} (any string without digits)
        {hline 1} the full model; {bf:# #} {hline 1} a reduced model with
        blocks of ({it:r} − 1) × ({it:c} − 1) cells, where {it:r}, {it:c}
        ≥ 3 are the given dimensions (edge blocks may be smaller), estimated
        by block-coordinate (Gauss-Seidel) sweeps. For example, {bf:6 6}
        gives blocks of 5 × 5 cells.{p_end}
{synopt :{opth red:uced(#)}}Position of the block of a reduced model whose
        results are loaded into {cmd:e()}, from {bf:-}{it:n} (the first of
        {it:n} blocks) to {it:n} (the last); a negative position counts from
        the last block (default {bf:-1}). Also allowed on
        replay.{p_end}

{syntab:Right-hand side}
{synopt :{opth brow:(strings:string)}}Row totals of {bf:X}, a
        {help varname:{it:varname}} or the name of an existing matrix.
        Required.{p_end}
{synopt :{opth bcol:(strings:string)}}Column totals of {bf:X}, a
        {help varname:{it:varname}} or the name of an existing matrix.
        Required.{p_end}
{synopt :{opth bval:(strings:string)}}Known cell values, the right-hand side
        of the rows of {bf:model()}, a {help varname:{it:varname}} or the
        name of an existing matrix.{p_end}

{syntab:Left-hand side}
{synopt :{opth s:lackvars(strings:string)}}Block {bf:S} of the slack
        coefficients of the totals, a {help varlist:{it:varlist}} or the
        name of an existing matrix, with one row per row and column total
        (row totals first) and entries in {{bf:0}, {bf:±1}}, a zero-padded
        subset of ±{bf:I}: {bf:+1} encodes a "≤" total and {bf:−1} a "≥"
        total; a total without a slack is an equality (least-squares) row.
        By default, the slacks are non-negative (see {bf:noslacksign}), so
        that a total is free on its feasible side and a least-squares row on
        its infeasible side. Ignored in the reduced model, with a
        note.{p_end}
{synopt :{opth mod:el(strings:string)}}Block {bf:M} of the model rows, a
        {help varlist:{it:varlist}} or the name of an existing matrix, with
        {it:mp} columns (the cells of {bf:X}, row by row) and the right-hand
        side {bf:bval()}; it encodes known cell values. In the reduced model,
        {bf:M} must consist of rows of the identity matrix, i.e. each row
        selects one cell.{p_end}
{synopt :{opth i:(#)}}Number of consecutive rows of {bf:X} summed by one row
        total (default {bf:1}); not supported in the reduced model.{p_end}
{synopt :{opth j:(#)}}Number of consecutive columns of {bf:X} summed by one
        column total (default {bf:1}); not supported in the reduced
        model.{p_end}
{synopt :{opt zerod:iagonal}}Add the soft model rows {it:x}ₖₖ = 0 for the
        diagonal of {bf:X} (least-squares rows). Mutually exclusive with
        {bf:exactdiagonal}.{p_end}
{synopt :{opt exact:diagonal}}Enforce exact zeros on the diagonal of {bf:X}
        by the bounds (0, 0) on the diagonal cells; the bounds must admit 0
        there. Mutually exclusive with {bf:zerodiagonal}.{p_end}
{synopt :{opt sym:metric}}Average the estimate with its transpose,
        {cmd:e(X)} = ({cmd:e(X)} + {cmd:e(X)}')/2, after the fit (after the
        sweeps in the reduced model). It applies to {cmd:e(X)} only; for a
        symmetric model, add symmetry rows to {bf:M} in a full
        model.{p_end}

{syntab:Prior information}
{synopt :{opth lower:bound(numlist)}}Lower bounds on the cells: a single
        value for all {it:mp} cells or one value per cell, row by row. A
        missing value ({bf:.} or {bf:.a}{hline 1}{bf:.z}) denotes an
        unbounded side ({bf:−∞}). The bounds are enforced exactly (block by
        block in the reduced model).{p_end}
{synopt :{opth upper:bound(numlist)}}Upper bounds on the cells, specified as
        in {bf:lowerbound()} (a missing value denotes {bf:+∞}).{p_end}
{synopt :{opth replace:value(numlist)}}Replacement value (a number or a
        missing value) for the cells of a full or block model whose bounded
        Step 1 did not converge and for the cells that violate their bounds
        by more than {bf:tolerance()}, also after {bf:symmetric}, together
        with their mirror cells (default {bf:.}). The replaced cells are
        marked in {cmd:e(replaced)}; in the reduced model, a replaced cell
        sets {cmd:e(converged)} to {bf:0} and {cmd:e(check_residual)} to
        missing. Mutually exclusive with {bf:keepestimates}.{p_end}
{synopt :{opt keep:estimates}}Do not replace any cell; {cmd:e(replaced)}
        is a zero matrix.{p_end}
{synopt :{opt noslacks:ign}}Do not require the slacks of {bf:S} to be
        non-negative (by default, they are if {bf:S} is supplied). Ignored in
        the reduced model.{p_end}
{synopt :{opt scale}}Equilibrate the columns of {bf:A}{bf:Z} to unit L2
        norms and solve both steps in the scaled variables.{p_end}
{synopt :{opth sweep:limit(#)}}Maximum number of block sweeps in the reduced
        model (default {bf:100}). The sweeps stop when the change of every
        cell between two sweeps is at most {bf:tolerance()} times its own
        scale plus a rounding floor (times {it:q}/(1 − {it:q}) while they
        contract slowly by a factor {it:q}; see
        {help tmpinv##methods:Methods}); otherwise, a note is displayed and
        the last table is returned ({cmd:e(converged)} = {bf:0}).{p_end}

{syntab:Estimation (first step)}
{synopt :{opth r:(#)}}Number of iterations of the residual-sign refinement
        of Step 1 (default {bf:1}). In the reduced model with more than one
        block, only {bf:r(1)} is supported.{p_end}
{synopt :{opth z:(name)}}Symmetric idempotent matrix (projector) {bf:Z} on
        the space of {bf:z} for the Bott-Duffin inverse. By default,
        {bf:Z} = {bf:I}, i.e. the Moore-Penrose inverse.{p_end}
{synopt :{opth rcond:(real)}}Relative cutoff on the singular values of
        {bf:A}{bf:Z} (of each block in the reduced model): {bf:0} {hline 1}
        the default √(max(rows, columns)·{it:ε}); {bf:-1} {hline 1} the value
        of {bf:tolerance()}; a number in (0, 1) {hline 1} the cutoff itself
        (default {bf:0}).{p_end}
{synopt :{opth tol:erance(real)}}Tolerance of the refinement, of the KKT
        check of Step 1, of the verification of Step 2, of the bound check of
        {bf:replacevalue()} and of the stopping rule and the check of the
        sweeps of the reduced model: {bf:-1} {hline 1} the square root of the
        machine epsilon; a number in (0, 1) {hline 1} the tolerance itself
        (default {bf:-1}).{p_end}
{synopt :{opth iter:ationlimit(#)}}Maximum number of refinement iterations
        and of active-set passes in Step 1; {bf:0} {hline 1} {bf:50}
        (default {bf:0}).{p_end}

{syntab:Estimation (second step)}
{synopt :{opt nofinal}}Skip Step 2, the convex correction, and return
        {bf:z} = {bf:ẑ}.{p_end}
{synopt :{opth alpha:(real)}}Weight {it:α} ∈ [0, 1] of the Step 2
        objective: {bf:0} {hline 1} Lasso (L1); {bf:1} {hline 1} Ridge (L2);
        in between {hline 1} Elastic Net (default {bf:1}). To choose
        {it:α} by cross-validation, see {cmd:estat cvalpha}.{p_end}
{synopt :{opth solv:er(string)}}Name of the CVXPY solver of Step 2, e.g.
        {bf:clarabel}, {bf:osqp} or {bf:scs}. By default, OSQP is used for
        {it:α} = 1 and CLARABEL otherwise, and a failed OSQP solve is
        retried with CLARABEL; a named solver is not retried.{p_end}
{synopt :{opth cvx:opt(string asis)}}Python keyword arguments for the
        CVXPY solver, e.g. {cmd:cvxopt(max_iter=1000)}.{p_end}

{syntab:Other}
{synopt :{opt miss:ingokay}}Keep the observations with missing values in
        the variables of {bf:brow()}, {bf:bcol()}, {bf:bval()},
        {bf:slackvars()} and {bf:model()} and pass these values as
        {cmd:numpy.nan}. {bf:pytmpinv} and {bf:pyclsp} require finite totals,
        known values and blocks and stop with an error if a value is
        missing.{p_end}
{synopt :{opth condtol:erance(real)}}Relative singular-value cutoff of the
        condition numbers (default {bf:1e-14}; a missing value also gives
        {bf:1e-14}). It is independent of {bf:rcond()}.{p_end}

{synoptline}
{p2colreset}{...}
{p 4 6 2}
{help varname} and {help varlist} in {bf:brow({help strings:{it:string}})},
{bf:bcol({help strings:{it:string}})}, {bf:bval({help strings:{it:string}})},
{bf:slackvars({help strings:{it:string}})} and
{bf:model({help strings:{it:string}})} may not contain time-series operators
or factor variables. They are filtered by {ifin}, and observations with
missing values are excluded unless {bf:missingokay} is specified; see
{help tsvarlist} and {help fvvarlist}.{p_end}
{p 4 6 2}
{opt by}, {opt collect}, {opt fp}, {opt rolling}, {opt statsby} and {cmd:xi}
are allowed; see {help prefix}.{p_end}
{marker weight}{...}
{p 4 6 2}
{cmd:weight}s are not allowed; see {help weight}.
{p_end}
{p 4 6 2}
See {ul:{bf:Postestimation}} for features available after estimation.{p_end}

{marker description}{...}
{title:Description}

{pstd}
{cmd:tmpinv} implements Tabular Matrix Problems via Pseudoinverse Estimation
(TMPinv), an application of the Convex Least Squares Programming (CLSP)
estimator (Bolotov 2025) to allocation problems (AP), or tabular matrix
problems (TM) for flow variables, such as transaction matrices and
input-output tables. A matrix {bf:X} ∈ ℝᵐˣᵖ is estimated from its known row
and column totals, known cells and bounds on the cells.

{pstd}
The estimation follows the CLSP 5.1 methodology and is performed by the
Python modules {bf:pytmpinv} and {bf:pyclsp}; {helpb tmpinvl2} is a pure
Mata implementation of the special case {it:α} = 1, and {helpb tmpinvi} a
wrapper with pre- and postestimation options for data in memory.

{marker methods}{...}
{title:Methods}

{pstd}
{bf:Canonical form.} The unknowns are the cells of {bf:X} stored row by
row, {bf:x} = vec({bf:X}ᵀ), {it:n} = {it:mp}. TMPinv solves an AP (TM)
problem of {helpb clsp}:

{phang2}{c -} the constraint rows {bf:C} are the row and column totals; for
{it:i} = {it:j} = 1, {bf:C} = [{bf:I}ₘ ⊗ {bf:1}ₚᵀ \ {bf:1}ₘᵀ ⊗ {bf:I}ₚ],
and grouped totals ({it:i}, {it:j} > 1) sum {it:i} consecutive rows or
{it:j} consecutive columns;{p_end}
{phang2}{c -} the right-hand side {bf:b} stacks the row totals
({cmd:brow()}), the column totals ({cmd:bcol()}) and the known values
({cmd:bval()}) of the model rows {bf:M} ({cmd:model()}), which select the
known cells;{p_end}
{phang2}{c -} {cmd:zerodiagonal} adds the soft model rows {it:x}ₖₖ = 0,
whereas {cmd:exactdiagonal} fixes the diagonal cells at zero by
bounds;{p_end}
{phang2}{c -} signed slacks ({cmd:slackvars()}) make a total an inequality
on its feasible side.{p_end}

{pstd}
{bf:The estimator.} CLSP solves the canonical system in two steps:

{p 8 11 2}
1. {bf:Step 1} finds the best least-squares fit of the totals and known
cells: the minimum-norm pseudoinverse solution or, with bounds on the cells
or signed slacks, a bounded least-squares solution (bounded-variable least
squares, BVLS) on the retained system {bf:A}ₖ, i.e. {bf:A}{bf:Z} with the
singular values below the cutoff {cmd:rcond()} set to zero.{p_end}
{p 8 11 2}
2. {bf:Step 2} (unless {cmd:nofinal}) keeps this fit and selects, among all
tables that attain it, the one closest to the unbounded pseudoinverse
estimate {bf:ẑ}₀ ({cmd:e(zhat0)}) in a Lasso, Ridge or Elastic Net sense
({it:α}), subject to the bounds.{p_end}

{pstd}
The properties that matter most in practice:

{phang2}{c -} {bf:Soft totals, exact bounds.} The totals, the known values
and the rows of {cmd:zerodiagonal} are least-squares rows: in an
inconsistent system, they are traded off against each other, although an
individual row may still be met exactly. Only the bounds on the cells and
the signs of the slacks are exact; a hard-constraint mode is not
implemented.{p_end}
{phang2}{c -} {bf:ρ and residual.} {it:ρ} ({cmd:e(rho)}) is the smallest
residual of the retained system {bf:A}ₖ under the bounds; {it:ρ} = 0 means
feasibility within this numerical rank, not that the totals hold exactly.
{cmd:e(residual)} is the residual on the original rows; it equals {it:ρ} up
to solver accuracy unless singular values were discarded.{p_end}
{phang2}{c -} {bf:α.} All values of {it:α} attain the same {it:ρ}; the
default {it:α} = 1 (Ridge) gives the minimum-norm table for {bf:Z} =
{bf:I}, {it:α} = 0 (Lasso) a table with the smallest L1 deviation from the
anchor (not necessarily unique; see {help tmpinv##examples:Examples}).
Without active bounds or signed slacks, Step 2 returns the Step 1 estimate
for every {it:α}.{p_end}
{phang2}{c -} {bf:Defaults and working set.} {cmd:rcond(0)} is the cutoff
√(max(rows, columns)·{it:ε}); the condition numbers use
{cmd:condtolerance()}, not {cmd:rcond()}. {cmd:e(n_fixed)} counts the
final working set of Step 1, not the cells at a bound.{p_end}

{pstd}
The solvers, the verification of Step 2, the fallbacks and the diagnostics
are those of {helpb clsp}; see {help clsp##methods:Methods} in {helpb clsp}.

{pstd}
{bf:Reduced model.} For large tables, {bf:X} can be split into contiguous
blocks of ({it:r} − 1) × ({it:c} − 1) cells, given as {it:string} = {bf:r c}
instead of {bf:full}. The blocks are fitted by block-coordinate
(Gauss-Seidel) sweeps: in each sweep, every block is fitted by CLSP to the
row and column totals net of the other blocks, with its known cells and
bounds.

{phang2}{c -} {bf:Start.} The sweeps start from the minimum-norm fit of the
totals, with the known values inserted and the bounds applied.{p_end}
{phang2}{c -} {bf:Stopping.} The sweeps stop when the change of every cell
between two sweeps is at most {cmd:tolerance()} times its own scale, the
larger of |{it:x}ᵢⱼ| and the terms |{it:b}ₖ| + Σ|{it:x}| of its smallest
row, column or known value, plus a rounding floor
30·{it:ε}·max(‖{bf:b}‖₂, max|{it:x}|) ({bf:b}: the totals and the known
values), or at {cmd:sweeplimit()}, with a note; {cmd:e(sweeps)} reports
their number. A tolerance of the largest cell, {cmd:tolerance()}·max|{bf:X}|
(until version 2.0.0), stopped the 4 × 4 table diag(10⁸, 1, 1, 1), with its
diagonal known, {bf:x} ≥ 0 and blocks {bf:3 3}, after 22 sweeps at 0.40 on the
diagonal instead of 1, while the unit cells still moved by 0.3 per sweep.{p_end}
{phang2}{c -} {bf:Slow contraction.} While the last three sweeps contract
steadily by a factor {it:q} (0.5 ≤ {it:q} < 1), a change within tolerance
can still leave a distance of about {it:q}/(1 − {it:q}) times it to the fit,
so that the change times {it:q}/(1 − {it:q}) must meet the rule; the table
is then extrapolated along the last sweep by {it:q}/(1 − {it:q}) (clipped to
the bounds), the extrapolation is undone if the next sweep changes the table
more than the last one did, and the sweep from it does not end the
sweeps.{p_end}
{phang2}{c -} {bf:Number of sweeps.} It depends on the problem (a few
to a few dozen in the examples). The tolerances scale with the cells, the
totals and the known values, so that the units of the table hardly change
it (the 4 × 4 table above takes 27 sweeps in units of 10⁻⁹, 1 and
10⁶).{p_end}
{phang2}{c -} {bf:Check.} When the sweeps stop, every total and known value
of the table is compared with its tolerance, √{cmd:tolerance()} times its
terms (as the row check of CLSP) plus 4 times the tolerances of the stopping
rule of its cells. If one is unmet while the row and column totals agree
(their sums differ by at most the smallest tolerance of a total), a note is
displayed: known values or bounds conflict with the totals, or the sweeps
stopped far from the fit. Totals that disagree cannot be met by any table,
and their least-squares fit, as in the full model, is not noted.{p_end}
{phang2}{c -} {bf:Convergence results.} {cmd:e(converged)} is {bf:1} if the
sweeps met the stopping rule, every block fit of the last sweep converged
and no cell was replaced; it does not cover the totals and known values (an
inconsistent table also converges). {cmd:e(check_change)} is the stopping
criterion of the last sweep (the largest change of a cell in units of its
tolerance, times {it:q}/(1 − {it:q}) of a slow contraction), and
{cmd:e(check_residual)} the largest residual of a total or known value of
{cmd:e(X)} in units of its tolerance (≤ 1: met).{p_end}
{phang2}{c -} {bf:Convergence.} If every block keeps the nonzero singular
directions needed for its least-squares update, the sweeps converge toward
a least-squares fit of the full problem, but not necessarily toward the
minimum-norm (Step 2) solution of the full model.{p_end}
{phang2}{c -} {bf:Partition.} {cmd:rcond()} is applied to the singular
values of each block separately, so that the result depends on the
partition.{p_end}
{phang2}{c -} {bf:Restrictions.} {bf:M} must consist of rows of the
identity matrix; {cmd:slackvars()} is ignored (with a note); grouped totals
({it:i}, {it:j} > 1) and, with more than one block, {cmd:r()} > 1 are
errors.{p_end}
{phang2}{c -} {bf:Results.} {cmd:e(X)} is the table after the last sweep;
the CLSP results in {cmd:e()} refer to the block {cmd:e(model_i)} of the
last sweep.{p_end}

{pstd}
{bf:After the fit.} With {cmd:symmetric}, the table is averaged with its
transpose, ({bf:X} + {bf:X}ᵀ)/2: for a symmetric problem ({cmd:brow()} =
{cmd:bcol()}, symmetric known values and bounds), the average is again a
least-squares fit, but, like the sweeps, not necessarily the one of the full
model. {cmd:e(check_residual)} describes the symmetrized table (which can
miss a known value whose mirror cell differs, as in the full model), the note
of the check the table of the sweeps. The cells of a full or block model whose
Step 1 did not converge ({cmd:e(step1)} {it:not converged}) and the cells
outside their bounds by more than {cmd:tolerance()} (with their mirror
cells under {cmd:symmetric}) are set to {cmd:replacevalue()} and marked in
{cmd:e(replaced)}, unless {cmd:keepestimates} is specified.

{marker postestimation}{...}
{title:Postestimation}

{pstd}
Row-deletion correlogram: the total RMSA of the constraint rows and the
effect of deleting each of them:
{break}
{cmdab:. tmpinv estat corr}
[{cmd:,} {it:options}]

{synoptset 35 tabbed}{...}
{synopthdr}
{synoptline}

{synopt :{opth red:uced(#)}}Position of the block of a reduced model to
        use, loaded into {cmd:e()}; a negative position counts from the last
        block (default {bf:-1}, the last block, also after a replay with
        another {bf:reduced()}).{p_end}
{synopt :{opt reset:}}Recompute the diagnostics instead of replaying the
        stored results.{p_end}
{synopt :{opth thresh:old(real)}}If positive, limit the output to the
        constraint rows with {bf:e(rmsa_i)} ≥
        {bf:threshold({help real:{it:real}})}.{p_end}
{synopt :{opt bar}}Display a vertical bar chart of {bf:e(rmsa_i)} or of the
        stored result named in {bf:matrix({help strings:{it:string}})}. For
        a matrix, a panel of bar charts is produced, with the number of
        columns set by {bf:ncols({help #:{it:#}})}. Mutually exclusive with
        {bf:hbar}.{p_end}
{synopt :{opt hbar}}Display a horizontal bar chart, as {bf:bar}. Mutually
        exclusive with {bf:bar}.{p_end}
{synopt :{opth mat:rix(string)}}Stored result in e() to graph (default
        {bf:rmsa_i}). Requires {bf:bar} or {bf:hbar}.{p_end}
{synopt :{opth ncol:s(#)}}Number of columns of the graph panel for a
        matrix (default {bf:1}). Requires {bf:bar} or {bf:hbar}.{p_end}

{synoptline}
{p2colreset}{...}

{pstd}
Bootstrap or Monte Carlo t-test for the mean of the NRMSE:
{break}
{cmdab:. tmpinv estat ttest}
[{cmd:,} {it:options}]

{synoptset 35 tabbed}{...}
{synopthdr}
{synoptline}

{synopt :{opth red:uced(#)}}Position of the block of a reduced model to
        use, loaded into {cmd:e()}; a negative position counts from the last
        block (default {bf:-1}, the last block, also after a replay with
        another {bf:reduced()}).{p_end}
{synopt :{opt reset:}}Draw a new sample instead of replaying the stored
        results.{p_end}
{synopt :{opth sample:size(#)}}Size of the sample of NRMSE values under
        H₀ (default {bf:50}).{p_end}
{synopt :{opth seed:(#)}}Random seed (default {cmd:e(seed)}, initially
        {bf:123456789}).{p_end}
{synopt :{opth dist:ribution(string)}}Distribution of the simulated
        {bf:b}: {bf:normal} (standard), {bf:uniform} (on [−1, 1)) or
        {bf:laplace} (scale 1) (default {bf:normal}). Used with
        {bf:simulate}.{p_end}
{synopt :{opt part:ial}}Test the partial NRMSE: in the simulation, the
        entries of {bf:b}_C are kept and those of {bf:b}_M are
        simulated.{p_end}
{synopt :{opt sim:ulate}}Monte Carlo test: refit the model with simulated
        right-hand sides {bf:b}. Otherwise, the fitted residuals are
        resampled (bootstrap) without re-estimation.{p_end}
{synopt:{opth l:evel(#)}}Confidence level (default {bf:95}).{p_end}

{synoptline}
{p2colreset}{...}

{pstd}
The results of the test are those of {helpb ttesti} and are stored in
{cmd:r()}.

{pstd}
Choice of {it:α} by {it:K}-fold cross-validation over the model rows (the
known cells) of the full model or of a block:
{break}
{cmdab:. tmpinv estat cvalpha}
[{cmd:,} {it:options}]

{synoptset 35 tabbed}{...}
{synopthdr}
{synoptline}

{synopt :{opth red:uced(#)}}Position of the block of a reduced model to
        use, loaded into {cmd:e()}; a negative position counts from the last
        block (default {bf:-1}, the last block, also after a replay with
        another {bf:reduced()}).{p_end}
{synopt :{opth alphas:(numlist)}}Candidate values of {it:α} in [{bf:0},
        {bf:1}] (default {bf:0 0.25 0.5 0.75 1}).{p_end}
{synopt :{opth folds:(#)}}Number of folds, at least {bf:2} (default
        {bf:5}).{p_end}
{synopt :{opth seed:(#)}}Random seed (default {cmd:e(seed)}).{p_end}

{synoptline}
{p2colreset}{...}

{pstd}
The rows of {bf:M} are split at random into folds; the rows of {bf:C} are
never held out. For each fold and candidate, the model is refitted without
the held-out rows, and the root mean squared prediction error (RMSE) of
their values is recorded. The largest valid {it:α} ({it:α} = 1 if it is a
candidate) is selected if its mean RMSE lies within the tie tolerance of the
smallest one; otherwise, the {it:α} with the smallest mean RMSE is selected
(see {help clsp##methods:Methods in clsp}). The model is not changed: to
apply the best {it:α}, rerun {cmd:tmpinv} with {bf:alpha()}.

{pstd}
The result is not informative (best {it:α} = 1) if there are no or too
few known cells, {bf:nofinal} is specified, no bounds or slack signs are
active under a diagonal {bf:Z}, all candidates give the same mean RMSE or
fewer than two candidates are valid. The results are stored in
{cmd:r(cv)} (columns {bf:alpha}, {bf:cv_rmse_mean}, {bf:cv_rmse_sd} and
{bf:valid}), {cmd:r(best)}, {cmd:r(informative)} and {cmd:r(reason)}.

{marker remarks}{...}
{title:Remarks}

{pstd}
{cmd:tmpinv} requires a Python 3 installation (Python 3.11 or later) set
with {cmd:python set exec}; see {helpb python}. A pure Stata alternative,
which solves Step 2 for {it:α} = 1 without a convex-programming solver, is
{helpb tmpinvl2}; a wrapper with pre- and postestimation options is
{helpb tmpinvi}.

{pstd}
For reproducibility across platforms, all CLSP implementations compute the
condition numbers from the singular values above the relative cutoff
{cmd:condtolerance()}·{it:σ}ₘₐₓ.

{pstd}
The same estimator is available in Python
({browse "https://pypi.org/project/pytmpinv/":pytmpinv}), R
({browse "https://cran.r-project.org/package=rtmpinv":rtmpinv}), Julia
({browse "https://github.com/econcz/TMPinv.jl":TMPinv.jl}, a port of rtmpinv)
and MATLAB ({browse "https://github.com/econcz/mtmpinv":mtmpinv}, which needs
the Optimization Toolbox only for {it:α} < 1). The MATLAB package is also on
{browse "https://www.mathworks.com/matlabcentral/fileexchange/185405-mtmpinv":MATLAB Central File Exchange}
and, as {cmd:matlab-mtmpinv}, in the conda channel {cmd:ilyabolotov}. Like this
command, the Julia and MATLAB ports follow the CLSP 5.1 methodology; their
READMEs contain similar examples with their output (examples with random data
differ by the random-number generator).

{marker examples}{...}
{title:Examples}

        * AP (TM), based on a symmetric input-output table, with 10% of
        * known values
        {cmd:. clear}
        {cmd:. local seed = 123456789}
        {cmd:. set   seed  `seed'}

        * sample (dataset)
        {cmd:. local m      = 20}
        {cmd:. local p      = 20}
        {cmd:. mata: X_true =     rnormal(`m', `p',  0,  1 )}
        {cmd:. mata: X_true =         abs( X_true + X_true') / 2.0}
        {cmd:. mata:            st_matrix("X_true", X_true)}
        {cmd:. mata: P      =       order(runiform(`m' * `p', 1), 1)}
        {cmd:. mata: idx    = (1::(`m' * `p'))[P][1..floor(0.1 * (`m' * `p'))]}

        * model
        {cmd:. mata: M      = I(`m' * `p')[idx,.]}
        {cmd:. mata:            st_matrix("M",    M    )}
        {cmd:. mata: b_row  =  quadrowsum(X_true)}
        {cmd:. mata:            st_matrix("brow", b_row)}
        {cmd:. mata: b_col  =  quadcolsum(X_true)'}
        {cmd:. mata:            st_matrix("bcol", b_col)}
        {cmd:. mata: b_val  =        vec(X_true')[idx,.]}
        {cmd:. mata:            st_matrix("bval", b_val)}
        {cmd:. local l      = 0}
        {cmd:. local u      = .}
        {cmd:. local LHS    "brow(brow) bcol(bcol) bval(bval) model(M) sym"}
        {cmd:. quiet tmpinv full,  `LHS' lower(`l') upper(`u') r(1) alpha(1.0)}

        * results
        {cmd:. display "true X:"}
        {cmd:. matlist X_true, nohalf}
        {cmd:. display "X_hat: "}
        {cmd:. matlist e(X), nohalf}
        {cmd:. mata: ss_res = sum((st_matrix("X_true")  - }{...}
{cmd:st_matrix("e(X)"))         :^2)}
        {cmd:. mata: ss_tot = sum((st_matrix("X_true") :- }{...}
{cmd:mean(st_matrix("X_true"))) :^2)}
        {cmd:. mata: st_numscalar("r2_user", 1 - ss_res/ss_tot)}
        {cmd:. di as res %-32s "R2_user_defined:" %5.4f r2_user}
        {cmd:. estat ttest, samplesize(30) seed(`seed')}

        * AP (TM), based on a trade matrix, with a zero diagonal and 20% of
        * known values, as a reduced model of (20, 20), as in Example 4 of the
        * pytmpinv README
        {cmd:. clear}
        {cmd:. local seed = 123456789}
        {cmd:. set   seed  `seed'}

        * sample (dataset)
        {cmd:. local m      = 40}
        {cmd:. local p      = 40}
        {cmd:. mata: X_true = abs(rnormal(`m', `p',  0,  1))}
        {cmd:. mata:                _diag(X_true, 0)}
        {cmd:. mata:            st_matrix("X_true", X_true)}
        {cmd:. mata: P      =       order(runiform(`m' * `p', 1), 1) }
        {cmd:. mata: idx    = (1::(`m' * `p'))[P][1..floor(0.2 * (`m' * `p'))]}

        * model
        {cmd:. mata: M      = I(`m' * `p')[idx,.]}
        {cmd:. mata:            st_matrix("M",    M    )}
        {cmd:. mata: b_row  =  quadrowsum(X_true)}
        {cmd:. mata:            st_matrix("brow", b_row)}
        {cmd:. mata: b_col  =  quadcolsum(X_true)'}
        {cmd:. mata:            st_matrix("bcol", b_col)}
        {cmd:. mata: b_val  =        vec(X_true')[idx,.]}
        {cmd:. mata:            st_matrix("bval", b_val)}
        {cmd:. local l      = 0}
        {cmd:. local u      = .}
        {cmd:. local LHS    "brow(brow) bcol(bcol) bval(bval) model(M) }{...}
{cmd:exactdiagonal"}
        {cmd:. quiet tmpinv 20 20, `LHS' lower(`l') upper(`u') r(1) alpha(1.0)}

        * results
        {cmd:. display "sweeps = " e(sweeps) ", converged = " }{...}
{cmd:e(converged) ", change = " %6.4f e(check_change) ", residual = " }{...}
{cmd:%6.4f e(check_residual)}
        {cmd:. display "true X:"}
        {cmd:. matlist X_true, nohalf}
        {cmd:. display "X_hat: "}
        {cmd:. matlist e(X), nohalf}
        {cmd:. mata: ss_res = sum((st_matrix("X_true")  - }{...}
{cmd:st_matrix("e(X)"))         :^2)}
        {cmd:. mata: ss_tot = sum((st_matrix("X_true") :- }{...}
{cmd:mean(st_matrix("X_true"))) :^2)}
        {cmd:. mata: st_numscalar("r2_user", 1 - ss_res/ss_tot)}
        {cmd:. di as res %-32s "R2_user_defined:" %5.4f r2_user}
        {cmd:. estat ttest, samplesize(30) seed(`seed')}

        * AP (TM) 3 x 3 with known row and column sums: lower, upper and
        * cell-specific bounds
        {cmd:. clear}
        {cmd:. matrix brow = (1 \ 10 \ 10)}
        {cmd:. matrix bcol = (1 \ 10 \ 10)}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. display "step1: " e(step1) ", rho = " %6.4f e(rho)}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0 0 0 0 0 0 }{...}
{cmd:0 0 5) upper(. . . . 4.5 . . . 5)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. display "step1: " e(step1) ", rho = " %6.4f e(rho)}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) upper(4.6)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. display "step1: " e(step1) ", rho = " %6.4f e(rho) ", }{...}
{cmd:residual = " %6.4f e(residual)}

        * AP (TM) 3 x 3 with x >= 0: a zero diagonal as soft model rows vs.
        * exact zeros via bounds
        {cmd:. matrix brow = (10 \ 1 \ 1)}
        {cmd:. matrix bcol = (10 \ 1 \ 1)}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) zerodiagonal}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. display "zerodiagonal: rho = " %6.4f e(rho)}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) exactdiagonal}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. display "exactdiagonal: rho = " %6.4f e(rho)}

        * AP (TM) 5 x 5 trade matrix with a zero diagonal and feasible totals
        {cmd:. set seed 42}
        {cmd:. mata: X_true = (2 * runiform(5, 5)) :* (1 :- I(5)); }{...}
{cmd:st_matrix("X_true", X_true)}
        {cmd:. mata: st_matrix("brow", rowsum(X_true)); st_matrix("bcol", }{...}
{cmd:colsum(X_true)')}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) exactdiagonal}
        {cmd:. mata: diagonal(st_matrix("e(X)"))'}
        {cmd:. display "residual = " %8.1e e(residual)}

        * AP (TM) 3 x 3 with inconsistent totals (row sums: 21, column sums: 22)
        * (with x >= 0, the Lasso table, alpha = 0, is one of many tables with
        * the same, smallest L1 distance to the anchor, also attained by the
        * Elastic Net and Ridge tables, and the solver returns one of them)
        {cmd:. matrix brow = (1 \ 10 \ 10)}
        {cmd:. matrix bcol = (1 \ 10 \ 11)}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) alpha(1)}
        {cmd:. display "unbounded: rho = " %6.4f e(rho) ", final = " }{...}
{cmd:e(final_status) ", solver = " e(solver)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) alpha(0)}
        {cmd:. display "x >= 0, alpha = 0: rho = " %6.4f e(rho) ", final }{...}
{cmd:= " e(final_status) ", solver = " e(solver)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. mata: printf("L1 distance to the anchor = %6.4f\n", }{...}
{cmd:sum(abs(st_matrix("e(z)") - st_matrix("e(zhat0)"))))}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) alpha(0.5)}
        {cmd:. display "x >= 0, alpha = 0.5: rho = " %6.4f e(rho) ", }{...}
{cmd:final = " e(final_status) ", solver = " e(solver)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) alpha(1)}
        {cmd:. display "x >= 0, alpha = 1: rho = " %6.4f e(rho) ", final }{...}
{cmd:= " e(final_status) ", solver = " e(solver)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. mata: printf("L1 distance to the anchor = %6.4f\n", }{...}
{cmd:sum(abs(st_matrix("e(z)") - st_matrix("e(zhat0)"))))}

        * AP (TM) 5 x 5 with x >= 0 and 6 noisy known values (an inconsistent
        * system), followed by the results
        {cmd:. clear}
        {cmd:. set seed 4}
        {cmd:. mata: X_true = 3 * runiform(5, 5); X_true = X_true :* }{...}
{cmd:(runiform(5, 5) :>= 0.3)}
        {cmd:. mata: idx = order(runiform(25, 1), 1)[1..6]; M = I(25)[idx, .]}
        {cmd:. mata: st_matrix("M", M); st_matrix("bval", M * }{...}
{cmd:vec(X_true') + 0.3 * rnormal(6, 1, 0, 1))}
        {cmd:. mata: st_matrix("brow", rowsum(X_true)); st_matrix("bcol", }{...}
{cmd:colsum(X_true)')}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) bval(bval) }{...}
{cmd:model(M) lower(0)}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. display "rho = " %6.4f e(rho) ", residual = " %6.4f }{...}
{cmd:e(residual) ", rank = " e(rank)}
        {cmd:. display "step1: " e(step1) ", rho: " e(rho_source) ", }{...}
{cmd:final: " e(final_status) ", solver: " e(solver)}
        {cmd:. display "kkt_error = " %8.1e e(kkt_error) ", bound_error = }{...}
{cmd:" %8.1e e(bound_error) ", eq_error = " %8.1e e(eq_error)}
        {cmd:. tmpinv}
        {cmd:. estat ttest, samplesize(30) seed(4) partial}

        * AP (TM) 3 x 3 symmetric table with an asymmetric cell-specific bound:
        * replacevalue() and keepestimates
        {cmd:. matrix brow = (3 \ 5 \ 4)}
        {cmd:. matrix bcol = (3 \ 5 \ 4)}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) upper(. }{...}
{cmd:0.1 . . . . . . .) symmetric}
        {cmd:. matlist e(X), format(%9.4f) nohalf}
        {cmd:. matlist e(replaced), nohalf}
        {cmd:. quiet tmpinv full, brow(brow) bcol(bcol) lower(0) upper(. }{...}
{cmd:0.1 . . . . . . .) symmetric keepestimates}
        {cmd:. matlist e(X), format(%9.4f) nohalf}

{marker results}{...}
{title:Stored results}

{pstd}
{cmd:tmpinv} stores the following in {cmd:e()}:

{synoptset 23 tabbed}{...}
{p2col 5 23 26 2: Scalars}{p_end}
{synopt:{cmd:e(N)}}number of observations in {cmd:e(sample)}{p_end}
{synopt:{cmd:e(r)}}number of refinement iterations performed in Step 1{p_end}
{synopt:{cmd:e(rcond)}}relative cutoff on the singular values ({bf:0}
       {hline 1} the default cutoff, {bf:-1} {hline 1} the
       tolerance){p_end}
{synopt:{cmd:e(tolerance)}}tolerance of the estimator{p_end}
{synopt:{cmd:e(alpha)}}weight {it:α} of the Step 2 objective{p_end}
{synopt:{cmd:e(rank)}}effective rank of {bf:A}{bf:Z}, i.e. the rank of
       {bf:A}ₖ{p_end}
{synopt:{cmd:e(rho)}}{it:ρ} = ‖{bf:b} − {bf:w}*‖₂, the smallest residual
       norm of the retained system {bf:A}ₖ under the bounds (missing with
       {bf:nofinal}){p_end}
{synopt:{cmd:e(residual)}}residual norm ‖{bf:b} − {bf:A}{bf:z}‖₂ on the
       original {bf:A}{p_end}
{synopt:{cmd:e(kappaC)}}condition number of [{bf:C}, {bf:S}, {bf:0}]{p_end}
{synopt:{cmd:e(kappaB)}}condition number of {bf:A}[{bf:C}, {bf:S},
       {bf:0}]⁺{p_end}
{synopt:{cmd:e(kappaA)}}condition number of {bf:A}{p_end}
{synopt:{cmd:e(rmsa)}}total RMSA of the constraint rows (after
       {cmd:estat corr}){p_end}
{synopt:{cmd:e(r2_partial)}}R² of the model rows {bf:M}{p_end}
{synopt:{cmd:e(nrmse)}}NRMSE of all rows of {bf:A}{p_end}
{synopt:{cmd:e(nrmse_partial)}}NRMSE of the model rows {bf:M}{p_end}
{synopt:{cmd:e(slack_sign)}}{bf:1} if the slacks of {bf:S} are
       non-negative, {bf:0} otherwise{p_end}
{synopt:{cmd:e(scale)}}{bf:1} if the columns of {bf:A}{bf:Z} are
       equilibrated, {bf:0} otherwise{p_end}
{synopt:{cmd:e(n_fixed)}}number of components of {bf:z} in the final
       working set of Step 1, i.e. fixed at a bound; it is not the number
       of binding bounds, since a free component can also end at a
       bound{p_end}
{synopt:{cmd:e(kkt_error)}}largest KKT violation of Step 1 (without
       bounds, of {bf:ẑ}₀, unweighted){p_end}
{synopt:{cmd:e(bound_error)}}largest bound violation of {bf:z}{p_end}
{synopt:{cmd:e(eq_error)}}equality error ‖{bf:A}ₖ{bf:z} − {bf:w}*‖₂ of
       Step 2 (missing with {bf:nofinal}){p_end}
{synopt:{cmd:e(converged)}}reduced model: {bf:1} if the sweeps met their
       stopping rule within {bf:sweeplimit()}, every block fit of the last
       sweep converged and no cell was replaced, {bf:0} otherwise (missing
       in the full model); the totals and the known values are not part of
       it (see {cmd:e(check_residual)}){p_end}
{synopt:{cmd:e(check_change)}}reduced model: the stopping criterion of the
       last sweep, the largest change of a cell in units of its tolerance,
       times {it:q}/(1 − {it:q}) of a slow contraction (≤ 1: settled;
       missing in the full model){p_end}
{synopt:{cmd:e(check_residual)}}reduced model: the largest residual of a
       total or known value of {cmd:e(X)} in units of its tolerance (≤ 1:
       met; missing if a cell was replaced and in the full model){p_end}
{p 8 8 2}(the scalars and macros of the CLSP model and all matrices except
{cmd:e(X)} and {cmd:e(replaced)} refer to the full model or to the block
{cmd:e(model_i)}; {cmd:e(sweeps)}, {cmd:e(converged)},
{cmd:e(check_change)} and {cmd:e(check_residual)} to the whole
table){p_end}

{p2col 5 23 26 2: Macros}{p_end}
{synopt:{cmd:e(cmdline)}}command as typed{p_end}
{synopt:{cmd:e(cmd)}}{cmd:tmpinv}{p_end}
{synopt:{cmd:e(estat_cmd)}}program used to implement {cmd:estat}{p_end}
{synopt:{cmd:e(title)}}title of the estimation{p_end}
{synopt:{cmd:e(model_i)}}position of the block loaded into {cmd:e()}
       ({bf:1} in the full model){p_end}
{synopt:{cmd:e(model_n)}}number of blocks ({bf:1} in the full model){p_end}
{synopt:{cmd:e(sweeps)}}number of block sweeps of the reduced model
       ({bf:.} in the full model){p_end}
{synopt:{cmd:e(final)}}{bf:True} if Step 2 was requested, {bf:False}
       otherwise{p_end}
{synopt:{cmd:e(step1)}}status of Step 1: {bf:converged},
       {bf:bvls fallback} or {bf:not converged: }{it:reason}{p_end}
{synopt:{cmd:e(rho_source)}}source of {bf:w}*: {bf:pinv}, {bf:bvls} or
       {bf:skipped} (with {bf:nofinal}){p_end}
{synopt:{cmd:e(final_status)}}status of Step 2: {bf:optimal},
       {bf:optimal_inaccurate}, {bf:skipped} or
       {bf:fallback: }{it:reason}{p_end}
{synopt:{cmd:e(solver)}}solver of Step 2, e.g. {bf:OSQP}, {bf:CLARABEL} or
       {bf:none (anchor feasible)}{p_end}
{synopt:{cmd:e(retry)}}reason of a retry with CLARABEL, or
       {bf:None}{p_end}
{synopt:{cmd:e(polish)}}whether the Step 2 solution was polished,
       i.e. passed the checks of the exact solution, every row in its own terms
       ({it:α} = 1: on its active set; with a diagonal {bf:Z}, every
       {it:α}: by the exact polish): {bf:True}, {bf:False} or
       {bf:None}{p_end}
{synopt:{cmd:e(seed)}}random seed of {cmd:estat ttest} and
       {cmd:estat cvalpha}{p_end}
{synopt:{cmd:e(distribution)}}distribution of the simulated {bf:b} in
       {cmd:estat ttest, simulate}{p_end}

{p2col 5 23 26 2: Matrices}{p_end}
{synopt:{cmd:e(X)}}{it:m} × {it:p} estimate of the whole table{p_end}
{synopt:{cmd:e(replaced)}}{it:m} × {it:p} indicator of the cells of
       {cmd:e(X)} set to {bf:replacevalue()} ({bf:1}) or not ({bf:0}){p_end}
{synopt:{cmd:e(zhat0)}}unbounded Step 1 estimate {bf:ẑ}₀ =
       {bf:A}ₖ⁺{bf:b}, the anchor of Step 2{p_end}
{synopt:{cmd:e(zhat)}}Step 1 estimate {bf:ẑ}{p_end}
{synopt:{cmd:e(z)}}final solution {bf:z}; equals {bf:ẑ} if Step 2 is
       skipped or falls back{p_end}
{synopt:{cmd:e(x)}}variable component {bf:x} of {bf:z} as a matrix of
       the full model or of the block{p_end}
{synopt:{cmd:e(y)}}slack component ({bf:y}, {bf:y}ᵣ) of {bf:z}{p_end}
{synopt:{cmd:e(x_lb)}}lower bounds on the cells (missing if
       unbounded){p_end}
{synopt:{cmd:e(x_ub)}}upper bounds on the cells (missing if
       unbounded){p_end}
{synopt:{cmd:e(z_lower)}}lower sensitivity band of {bf:z}, based on
       {it:κ}({bf:A}){p_end}
{synopt:{cmd:e(z_upper)}}upper sensitivity band of {bf:z}, based on
       {it:κ}({bf:A}){p_end}
{synopt:{cmd:e(x_lower)}}lower sensitivity band of {bf:x}{p_end}
{synopt:{cmd:e(x_upper)}}upper sensitivity band of {bf:x}{p_end}
{synopt:{cmd:e(y_lower)}}lower sensitivity band of {bf:y}{p_end}
{synopt:{cmd:e(y_upper)}}upper sensitivity band of {bf:y}{p_end}

{p2col 5 23 26 2: Functions}{p_end}
{synopt:{cmd:e(sample)}}marks estimation sample{p_end}
{p2colreset}{...}

{pstd}
Hidden results, listed by {cmd:ereturn list, all}, hold the internal state:
{cmd:e(iteration_limit)}, {cmd:e(r_max)}, {cmd:e(tol_v)},
{cmd:e(rmsa_failures)} and {cmd:e(nrmse_ttest_failures)}; the matrices
{cmd:e(A)}, {cmd:e(rhs)}, {cmd:e(Z)}, {cmd:e(C_idx)}, {cmd:e(sv_discarded)},
{cmd:e(rmsa_i)}, {cmd:e(rmsa_d*)} and {cmd:e(nrmse_ttest)}; the fitted
(block) models {cmd:e(tmpinv)} and the flag {cmd:e(full)}, from which
{cmd:estat} and the replay reproduce the fit.

{pstd}
In addition, the following is stored in {cmd:r()} (the {cmd:r(rmsa_*)}
matrices after {cmd:estat corr}):

{synoptset 23 tabbed}{...}
{p2col 5 23 26 2: Macros}{p_end}
{synopt:{cmd:r(inverse)}}type of the generalized inverse
       ({bf:Moore-Penrose} or {bf:Bott-Duffin}){p_end}
{synopt:{cmd:r(x_bounds)}}bounds on the cells as displayed in the
       summary{p_end}

{p2col 5 23 26 2: Matrices}{p_end}
{synopt:{cmd:r(rmsa_i)}}summary statistics (min, max, mean, sd) of the
       RMSAᵢ after deleting each constraint row{p_end}
{synopt:{cmd:r(rmsa_dkappaC)}}summary statistics of the changes of
       {cmd:e(kappaC)} after deleting each constraint row{p_end}
{synopt:{cmd:r(rmsa_dkappaB)}}summary statistics of the changes of
       {cmd:e(kappaB)} after deleting each constraint row{p_end}
{synopt:{cmd:r(rmsa_dkappaA)}}summary statistics of the changes of
       {cmd:e(kappaA)} after deleting each constraint row{p_end}
{synopt:{cmd:r(rmsa_dnrmse)}}summary statistics of the changes of
       {cmd:e(nrmse)} after deleting each constraint row{p_end}
{synopt:{cmd:r(rmsa_dzhat)}}summary statistics of the changes of
       {cmd:e(zhat)} (L2 norm) after deleting each constraint row{p_end}
{synopt:{cmd:r(rmsa_dz)}}summary statistics of the changes of {cmd:e(z)}
       (L2 norm) after deleting each constraint row{p_end}
{synopt:{cmd:r(rmsa_dx)}}summary statistics of the changes of {cmd:e(x)}
       (L2 or Frobenius norm) after deleting each constraint row{p_end}
{synopt:{cmd:r(z_lower)}}summary statistics of the lower sensitivity band
       of {bf:z}{p_end}
{synopt:{cmd:r(z_upper)}}summary statistics of the upper sensitivity band
       of {bf:z}{p_end}
{synopt:{cmd:r(x_lower)}}summary statistics of the lower sensitivity band
       of {bf:x}{p_end}
{synopt:{cmd:r(x_upper)}}summary statistics of the upper sensitivity band
       of {bf:x}{p_end}
{synopt:{cmd:r(y_lower)}}summary statistics of the lower sensitivity band
       of {bf:y}{p_end}
{synopt:{cmd:r(y_upper)}}summary statistics of the upper sensitivity band
       of {bf:y}{p_end}
{p2colreset}{...}

{pstd}
The results in {cmd:r()} are updated when the command is replayed and are
replaced by any later r-class command, including {cmd:estat corr},
{cmd:estat ttest} and {cmd:estat cvalpha}.

{marker warnings}{...}
{title:Warnings and troubleshooting}

{pstd}
{cmd:tmpinv} displays the warnings of {bf:pytmpinv} and {bf:pyclsp} (Python
{it:RuntimeWarning}s and {it:UserWarning}s) as notes ({cmd:note: ...}) and
their input errors as error messages. The estimates are still returned after a
note. The outcome is recorded in {cmd:e(step1)} and {cmd:e(final_status)},
together with the achieved errors {cmd:e(kkt_error)}, {cmd:e(bound_error)} and
{cmd:e(eq_error)}.

{pstd}
A fit is usable as intended if {cmd:e(step1)} is {it:converged} or
{it:bvls fallback} and {cmd:e(final_status)} does not start with
{it:fallback}.

{pstd}
The notes, their meaning and remedies:

{phang}{bf:note: User-provided S is ignored in the reduced model.}{p_end}
{pmore}{cmd:slackvars()} was specified with a reduced model. {it:Remedy:}
fit the full model to use signed slacks.{p_end}

{phang}{bf:note: Reduced model: the block sweeps did not converge in …}
{bf:sweeps (largest change of a cell … times its tolerance…); increase}
{bf:sweep_limit.}{p_end}
{pmore}The last table is returned ({cmd:e(converged)} = {bf:0}); it may not
reproduce the totals. The change is reported in units of the tolerance of
the cell (and times {it:q}/(1 − {it:q}) of a slow contraction).
{it:Remedy:} increase {cmd:sweeplimit()} or use larger blocks.{p_end}

{phang}{bf:note: Reduced model: after … sweeps, a total or known value of}
{bf:the table is unmet by … times its tolerance, although the row and}
{bf:column totals agree (…); compare with the full model.}{p_end}
{pmore}Known values or bounds that conflict with the totals, or sweeps that
stopped far from the fit ({cmd:e(check_residual)} > 1). {it:Remedy:}
compare with the full model ({bf:full}), whose least-squares fit shows
whether the data conflict.{p_end}

{phang}{bf:note: Bounded least-squares active set did not converge}
{bf:(<reason>); using scipy BVLS}{p_end}
{pmore}The active-set method of the bounded Step 1 cycled ({it:cycle}),
reached {cmd:iterationlimit()} passes ({it:iteration_limit}) or failed the
KKT verification ({it:KKT error … > tol_g = …}).
{cmd:scipy.optimize.lsq_linear} solved the same problem, and its solution
passed the same verification; {cmd:e(step1)} is {it:bvls fallback}.
{it:Remedy:} usually none, since the result is a verified bounded
least-squares solution. If the note occurs often, equilibrate the columns
({cmd:scale}) or, for {it:iteration_limit}, increase
{cmd:iterationlimit()}.{p_end}

{phang}{bf:note: Bounded least-squares active set did not converge}
{bf:(<reason>; scipy BVLS: <error>); the last feasible estimate is}
{bf:kept}{p_end}
{pmore}Both methods failed. {cmd:e(zhat)} is the last feasible point of the
active-set method: it satisfies the bounds but is not a verified minimizer.
{cmd:e(step1)} is {it:not converged: <reason>}, and {cmd:e(kkt_error)}
reports its KKT violation. Step 2 is still run, but its target {bf:w}* is
then not the bounded least-squares fit. {it:Remedy:} do not use the
estimate as a least-squares solution; equilibrate the columns with
{cmd:scale} (or rescale the columns and the bounds before the fit) or
discard near-null directions with a larger {cmd:rcond()}.{p_end}

{phang}{bf:note: Step 2 failed (<reason>); falling back to zhat}{p_end}
{pmore}The solution of Step 2 was not accepted: the solver raised an error,
returned a status other than {it:optimal} or {it:optimal_inaccurate} or
failed the verification ({it:verification failed: …} or, for the check of
the returned solution, {it:final verification failed: …}). With the default
solver for {it:α} = 1 (OSQP), this happens only after a retry with
CLARABEL. The Step 1 estimate is returned ({cmd:e(z)} = {cmd:e(zhat)}),
{cmd:e(final_status)} is {it:fallback: <reason>}, and {cmd:e(residual)} is
that of {bf:ẑ}.{p_end}
{pmore}{it:Remedy:} the Step 1 estimate remains a (bounded) least-squares
solution, and only the selection by {it:α} is lost. Try {cmd:scale},
another solver ({cmd:solver(clarabel)}, {cmd:solver(ecos)} or
{cmd:solver(scs)}) or solver options in {cmd:cvxopt()}. Without active
bounds or signed slacks and with a diagonal {bf:Z}, Step 2 does not change
{bf:ẑ}, and {cmd:nofinal} skips it.{p_end}

{pstd}
The notes of {cmd:estat corr}, {cmd:estat ttest} and {cmd:estat cvalpha} are
those of {help clsp##warnings:clsp}. Invalid inputs (e.g. totals of the wrong
length, {cmd:model()} without {cmd:bval()}, malformed bounds, an invalid
specification of the reduced model or {cmd:symmetric} for a non-square
table) stop with an error message that names the problem.

{marker limitations}{...}
{title:Limitations}

{phang}{c -} {bf:Soft totals and known values.} The totals, the known values
and the rows of {cmd:zerodiagonal} are least-squares rows: in an
inconsistent system, they are traded off against each other and are in
general not met exactly, although an individual row may still be met
exactly. Exact restrictions are available only as bounds (non-negativity,
upper limits, fixed cells by equal bounds, {cmd:exactdiagonal}); signed
slacks ({cmd:slackvars()}) make a total an inequality only on its feasible
side.{p_end}
{phang}{c -} {bf:Reduced model.} If every block keeps the nonzero singular
directions needed for its least-squares update (as with the default
cutoff), the sweeps converge toward a least-squares fit of the full problem,
but not necessarily toward the minimum-norm (Step 2) solution of the full
model, so that the estimate differs from the full-model estimate when the
least-squares solution is not unique.{p_end}
{pmore}A cutoff {cmd:rcond()} applies to the singular values of each block
separately, so that the sweeps then fit another objective than the full
model with the same cutoff, and the result depends on the partition
{cmd:reduced()}. The tolerances of the sweeps scale with the cells, the
totals and the known values, so that the units of the table hardly change
the number of sweeps. The convergence is linear and can be slow (one CLSP
fit per block and sweep): the stopping rule allows for a slow contraction,
the extrapolation shortens it, reaching {cmd:sweeplimit()} issues a note,
and a total or known value left unmet although the totals agree issues
another ({cmd:e(check_residual)}).{p_end}
{pmore}The model rows must select cells; signed slacks and grouped totals
({it:i}, {it:j} > 1) and, with more than one block, {cmd:r()} > 1 are not
supported; the stored diagnostics refer to the block fits of the last sweep
only ({cmd:e(model_i)},
{cmd:e(model_n)}).{p_end}
{phang}{c -} {bf:Symmetrization after the fit.} {cmd:symmetric} averages the
estimate with its transpose after the fit: asymmetric bounds can then be
violated (the cells concerned are set to {cmd:replacevalue()}), and known
cells are preserved only if their mirror cells are known with the same
values.{p_end}
{phang}{c -} {bf:Step 2 needs active bounds.} Without bounds (and signed
slacks), Step 2 returns the Step 1 estimate for every {it:α}.{p_end}
{phang}{c -} {bf:Heuristic diagnostics.} The t-tests, the sensitivity bands
and the correlogram are heuristic diagnostics without statistical coverage
(see {help clsp##limitations:Limitations} in {helpb clsp}).{p_end}
{phang}{c -} {bf:Dense matrices.} All matrices are dense, and the number of
unknowns is {it:mp}: the canonical matrix of a full model has ({it:m} +
{it:p} + {it:l}) × {it:mp} entries, and its singular value decomposition
and the ({it:mp}) × ({it:mp}) projector {bf:Z} are computed and stored. The
Python implementation needs about 0.3 s and 20 MB for a 40 × 40 table and
4 s and 328 MB for an 80 × 80 table ({cmd:lowerbound(0)}); larger tables
require the reduced model or another method.{p_end}

{marker whatsnew}{...}
{title:What's new in version 2.1.0}

{pstd}
Version 2.1.0 follows {bf:pytmpinv} 5.1.0 and {bf:pyclsp} 5.1.0, which it
requires (componentwise tolerances, connected blocks and range-safe norms of
CLSP; see their changelogs):

{p 8 10 2}
- reduced model: the sweeps stopped when the largest change of a cell was
below {bf:tolerance()}·max|{bf:X}|, a tolerance of the largest cell, so that
small cells next to large ones could stop far from the fit, converged and
without a note (the 4 × 4 table diag(10⁸, 1, 1, 1) with its diagonal known,
{bf:x} ≥ 0 and blocks {bf:3 3} stopped after 22 sweeps at 0.40 on the diagonal
instead of 1). The sweeps now stop when the change of every cell is at most
{bf:tolerance()} times its own scale plus a rounding floor and, while they
contract steadily by a factor {it:q}, when the change times {it:q}/(1 − {it:q})
is; such a contraction is extrapolated along the last sweep. The table above is
now met to 2·10⁻⁹ after 27 sweeps, and Example 4 of the {bf:pytmpinv} README
takes 11 sweeps instead of 31;{p_end}
{p 8 10 2}
- reduced model: when the sweeps stop, every total and known value is
checked, and a note is displayed if one is unmet while the row and column
totals agree; the note at {bf:sweeplimit()} reports the largest change of a
cell in units of its tolerance;{p_end}
{p 8 10 2}
- new stored results {cmd:e(converged)}, {cmd:e(check_change)} and
{cmd:e(check_residual)} (missing in the full model), displayed in the
summary of a reduced model below the number of sweeps;{p_end}
{p 8 10 2}
- {cmd:lowerbound()}, {cmd:upperbound()} and {cmd:replacevalue()} keep the
numbers as typed, at full double precision; read as a {it:numlist}, they were
rounded to 13 significant digits (a fixed bound of 1866501084.0716588 became
1866501084.072, and another unknown of the same fit moved by 10⁻³); ranges such
as {bf:0/5} are expanded as before;{p_end}
{p 8 10 2}
- documentation: the Lasso table ({it:α} = 0) of the example with
inconsistent totals is one of many tables with the same, smallest L1
distance to the anchor (also attained by the Elastic Net and Ridge tables),
and the solver returns one of them.{p_end}

{title:What's new in version 2.0.0}

{pstd}
Version 2.0.0 follows the CLSP 5.0 methodology of {bf:pytmpinv} 5.0.0 and
{bf:pyclsp} 5.0.0, which it requires:

{p 8 10 2}
- the bounds on the cells are enforced exactly by CLSP (block-wise in the
reduced model) instead of being repaired afterwards; {bf:replacevalue()} is a
safeguard for non-converged blocks and violations after symmetrization, with
the replaced cells marked in the new {cmd:e(replaced)}, and the new
{bf:keepestimates} disables it;{p_end}
{p 8 10 2}
- a single value of {bf:lowerbound()} or {bf:upperbound()} applies to all cells
also when the other bound is given per cell (it bounded only the first
cell);{p_end}
{p 8 10 2}
- the reduced model is estimated by block-coordinate (Gauss-Seidel) sweeps
(new {bf:sweeplimit()} and {cmd:e(sweeps)}), so that the reduced solution is
fitted to the row and column totals of the full table;{p_end}
{p 8 10 2}
- new options {bf:exactdiagonal}, {bf:noslacksign} (the slacks of {bf:S} are
non-negative by default), {bf:scale} and {bf:solver()}; {bf:alpha()} takes a
single value, and {it:α} is chosen by cross-validation with the new
{cmd:estat cvalpha};{p_end}
{p 8 10 2}
- new stored results of the CLSP model: {cmd:e(rank)}, {cmd:e(rho)},
{cmd:e(residual)}, {cmd:e(zhat0)}, {cmd:e(x_lb)}, {cmd:e(x_ub)}, the statuses of
both steps and the achieved errors;{p_end}
{p 8 10 2}
- the fitted (block) models are stored in {cmd:e()}, so that {cmd:estat}
reproduces them exactly and keeps the results of {cmd:estat corr} and
{cmd:estat ttest} for each block;{p_end}
{p 8 10 2}
- {bf:if}, {bf:in} and {cmd:by} were not applied to the data passed to
{bf:pytmpinv} (the whole dataset was used); this is fixed;{p_end}
{p 8 10 2}
- an unknown option produces an error instead of being ignored, an invalid
{bf:cvxopt()} a Stata error instead of a Python traceback, and
{cmd:estat ttest} without a finite NRMSE sample (e.g. no {bf:model()} rows)
only the note of {bf:pyclsp} instead of the error "no observations".{p_end}

{title:Author}

{pstd}
{bf:Ilya Bolotov}
{break}Prague University of Economics and Business
{break}Prague, Czech Republic
{break}{browse "mailto:ilya.bolotov@vse.cz":ilya.bolotov@vse.cz}

{pstd}
    Thanks for citing this software and my works on the topic:

{p 8 8 2}
Bolotov, I. (2026). TMPINV: Stata module solving Tabular Matrix Problems via
    Pseudoinverse Estimation (TMPinv) is a modular two-step estimator for
    solving underdetermined, ill-posed, or structurally constrained allocation
    problems using least-squares and convex optimization. Available from
    {browse "https://ideas.repec.org/c/boc/bocode/s459131.html"}.

{p 8 8 2}
    Bolotov, I. (2025). CLSP: Linear Algebra Foundations of a Modular Two-Step
    Convex Optimization-Based Estimator for Ill-Posed Problems. Mathematics,
    13(21), 3476. Available from
    {browse "https://doi.org/10.3390/math13213476"}.
