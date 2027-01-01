# tmpinv

Tabular Matrix Problems via Pseudoinverse Estimation (TMPinv), a two-step estimator for underdetermined, ill-posed or structurally constrained allocation problems using least squares and convex optimization.

[SSC](https://ideas.repec.org/c/boc/bocode/s459131.html) · [Conda](https://anaconda.org/ilyabolotov/stata-tmpinv) · [Releases](https://github.com/econcz/stata-tmpinv/releases) · [License](#license)

This page is the help file of the command (`help tmpinv` in Stata). Underlined letters in the names of options are the shortest abbreviation.

## Contents

[Installation](#installation) · [Requirements](#requirements) · [Syntax](#syntax) · [Description](#description) · [Methods](#methods) · [Postestimation](#postestimation) · [Remarks](#remarks) · [Examples](#examples) · [Stored results](#stored-results) · [Warnings and troubleshooting](#warnings-and-troubleshooting) · [Limitations](#limitations) · [What's new in version 2.1.0](#whats-new-in-version-210) · [What's new in version 2.0.0](#whats-new-in-version-200) · [Author](#author) · [License](#license)

## Installation

From SSC, in Stata:

```stata
ssc install tmpinv, replace
```

From Conda, in a terminal:

```sh
conda install -c ilyabolotov stata-tmpinv
```

Then add the folder of the package to the search path of Stata, with the path of the Conda environment in place of `prefix`:

```stata
adopath ++ "prefix/share/stata/ado"
```

Or copy the files of the [latest release](https://github.com/econcz/stata-tmpinv/releases/latest) into a folder on the `adopath`, e.g., the PERSONAL folder. The version on SSC can be older than the one here.

## Requirements

Stata has no native convex optimization tools, so the estimation is performed by the Python 3 module **pytmpinv** (version **5.1.0** or later, with **pyclsp** 5.1.0 or later) through Stata's Python integration. The module can be installed from the system shell:

```stata
shell pip install pytmpinv
shell conda install -c ilyabolotov -y pytmpinv
```

Install it into the Python that Stata uses (`python query`), e.g. with that Python's `-m pip install pytmpinv`, or in its conda environment.

## Syntax

<pre><b>tmpinv</b> <i>string</i> [<i>if</i>] [<i>in</i>] [<b>,</b> <i>options</i>]</pre>

| Option | Description |
|:---|:---|
| **Problem definition** | |
| *string* | Model: **full** (any string without digits) – the full model; **# #** – a reduced model with blocks of (*r* − 1) × (*c* − 1) cells, where *r*, *c* ≥ 3 are the given dimensions (edge blocks may be smaller), estimated by block-coordinate (Gauss-Seidel) sweeps. For example, **6 6** gives blocks of 5 × 5 cells. |
| <code><ins>red</ins>uced(<i>#</i>)</code> | Position of the block of a reduced model whose results are loaded into `e()`, from <b>-</b>*n* (the first of *n* blocks) to *n* (the last); a negative position counts from the last block (default **-1**). Also allowed on replay. |
| **Right-hand side** | |
| <code>brow(<i>string</i>)</code> | Row totals of **X**, a *varname* or the name of an existing matrix. Required. |
| <code>bcol(<i>string</i>)</code> | Column totals of **X**, a *varname* or the name of an existing matrix. Required. |
| <code>bval(<i>string</i>)</code> | Known cell values, the right-hand side of the rows of **model()**, a *varname* or the name of an existing matrix. |
| **Left-hand side** | |
| <code><ins>s</ins>lackvars(<i>string</i>)</code> | Block **S** of the slack coefficients of the totals, a *varlist* or the name of an existing matrix, with one row per row and column total (row totals first) and entries in {**0**, **±1**}, a zero-padded subset of ±**I**: **+1** encodes a "≤" total and **−1** a "≥" total; a total without a slack is an equality (least-squares) row. By default, the slacks are non-negative (see **noslacksign**), so that a total is free on its feasible side and a least-squares row on its infeasible side. Ignored in the reduced model, with a note. |
| <code><ins>mod</ins>el(<i>string</i>)</code> | Block **M** of the model rows, a *varlist* or the name of an existing matrix, with *mp* columns (the cells of **X**, row by row) and the right-hand side **bval()**; it encodes known cell values. In the reduced model, **M** must consist of rows of the identity matrix, i.e. each row selects one cell. |
| <code>i(<i>#</i>)</code> | Number of consecutive rows of **X** summed by one row total (default **1**); not supported in the reduced model. |
| <code>j(<i>#</i>)</code> | Number of consecutive columns of **X** summed by one column total (default **1**); not supported in the reduced model. |
| <code><ins>zerod</ins>iagonal</code> | Add the soft model rows *x*ₖₖ = 0 for the diagonal of **X** (least-squares rows). Mutually exclusive with **exactdiagonal**. |
| <code><ins>exact</ins>diagonal</code> | Enforce exact zeros on the diagonal of **X** by the bounds (0, 0) on the diagonal cells; the bounds must admit 0 there. Mutually exclusive with **zerodiagonal**. |
| <code><ins>sym</ins>metric</code> | Average the estimate with its transpose, `e(X)` = (`e(X)` + `e(X)`')/2, after the fit (after the sweeps in the reduced model). It applies to `e(X)` only; for a symmetric model, add symmetry rows to **M** in a full model. |
| **Prior information** | |
| <code><ins>lower</ins>bound(<i>numlist</i>)</code> | Lower bounds on the cells: a single value for all *mp* cells or one value per cell, row by row. A missing value (**.** or **.a**–**.z**) denotes an unbounded side (**−∞**). The bounds are enforced exactly (block by block in the reduced model). |
| <code><ins>upper</ins>bound(<i>numlist</i>)</code> | Upper bounds on the cells, specified as in **lowerbound()** (a missing value denotes **+∞**). |
| <code><ins>replace</ins>value(<i>numlist</i>)</code> | Replacement value (a number or a missing value) for the cells of a full or block model whose bounded Step 1 did not converge and for the cells that violate their bounds by more than **tolerance()**, also after **symmetric**, together with their mirror cells (default **.**). The replaced cells are marked in `e(replaced)`; in the reduced model, a replaced cell sets `e(converged)` to **0** and `e(check_residual)` to missing. Mutually exclusive with **keepestimates**. |
| <code><ins>keep</ins>estimates</code> | Do not replace any cell; `e(replaced)` is a zero matrix. |
| <code><ins>noslacks</ins>ign</code> | Do not require the slacks of **S** to be non-negative (by default, they are if **S** is supplied). Ignored in the reduced model. |
| `scale` | Equilibrate the columns of **AZ** to unit L2 norms and solve both steps in the scaled variables. |
| <code><ins>sweep</ins>limit(<i>#</i>)</code> | Maximum number of block sweeps in the reduced model (default **100**). The sweeps stop when the change of every cell between two sweeps is at most **tolerance()** times its own scale plus a rounding floor (times *q*/(1 − *q*) while they contract slowly by a factor *q*; see [Methods](#methods)); otherwise, a note is displayed and the last table is returned (`e(converged)` = **0**). |
| **Estimation (first step)** | |
| <code>r(<i>#</i>)</code> | Number of iterations of the residual-sign refinement of Step 1 (default **1**). In the reduced model with more than one block, only **r(1)** is supported. |
| <code>z(<i>name</i>)</code> | Symmetric idempotent matrix (projector) **Z** on the space of **z** for the Bott-Duffin inverse. By default, **Z** = **I**, i.e. the Moore-Penrose inverse. |
| <code>rcond(<i>real</i>)</code> | Relative cutoff on the singular values of **AZ** (of each block in the reduced model): **0** – the default √(max(rows, columns)·*ε*); **-1** – the value of **tolerance()**; a number in (0, 1) – the cutoff itself (default **0**). |
| <code><ins>tol</ins>erance(<i>real</i>)</code> | Tolerance of the refinement, of the KKT check of Step 1, of the verification of Step 2, of the bound check of **replacevalue()** and of the stopping rule and the check of the sweeps of the reduced model: **-1** – the square root of the machine epsilon; a number in (0, 1) – the tolerance itself (default **-1**). |
| <code><ins>iter</ins>ationlimit(<i>#</i>)</code> | Maximum number of refinement iterations and of active-set passes in Step 1; **0** – **50** (default **0**). |
| **Estimation (second step)** | |
| `nofinal` | Skip Step 2, the convex correction, and return **z** = **ẑ**. |
| <code>alpha(<i>real</i>)</code> | Weight *α* ∈ \[0, 1\] of the Step 2 objective: **0** – Lasso (L1); **1** – Ridge (L2); in between – Elastic Net (default **1**). To choose *α* by cross-validation, see `estat cvalpha`. |
| <code><ins>solv</ins>er(<i>string</i>)</code> | Name of the CVXPY solver of Step 2, e.g. **clarabel**, **osqp** or **scs**. By default, OSQP is used for *α* = 1 and CLARABEL otherwise, and a failed OSQP solve is retried with CLARABEL; a named solver is not retried. |
| <code><ins>cvx</ins>opt(<i>string asis</i>)</code> | Python keyword arguments for the CVXPY solver, e.g. `cvxopt(max_iter=1000)`. |
| **Other** | |
| <code><ins>miss</ins>ingokay</code> | Keep the observations with missing values in the variables of **brow()**, **bcol()**, **bval()**, **slackvars()** and **model()** and pass these values as `numpy.nan`. **pytmpinv** and **pyclsp** require finite totals, known values and blocks and stop with an error if a value is missing. |
| <code><ins>condtol</ins>erance(<i>real</i>)</code> | Relative singular-value cutoff of the condition numbers (default **1e-14**; a missing value also gives **1e-14**). It is independent of **rcond()**. |

`varname` and `varlist` in <b>brow(</b>***string***<b>)</b>, <b>bcol(</b>***string***<b>)</b>, <b>bval(</b>***string***<b>)</b>, <b>slackvars(</b>***string***<b>)</b> and <b>model(</b>***string***<b>)</b> may not contain time-series operators or factor variables. They are filtered by `[if] [in]`, and observations with missing values are excluded unless **missingokay** is specified; see `tsvarlist` and `fvvarlist`.

`by`, `collect`, `fp`, `rolling`, `statsby` and `xi` are allowed; see `prefix`.

`weight`s are not allowed; see `weight`.

See [**Postestimation**](#postestimation) for features available after estimation.

## Description

`tmpinv` implements Tabular Matrix Problems via Pseudoinverse Estimation (TMPinv), an application of the Convex Least Squares Programming (CLSP) estimator (Bolotov 2025) to allocation problems (AP), or tabular matrix problems (TM) for flow variables, such as transaction matrices and input-output tables. A matrix **X** ∈ ℝᵐˣᵖ is estimated from its known row and column totals, known cells and bounds on the cells.

The estimation follows the CLSP 5.1 methodology and is performed by the Python modules **pytmpinv** and **pyclsp**; [`tmpinvl2`](https://github.com/econcz/stata-tmpinvl2) is a pure Mata implementation of the special case *α* = 1, and [`tmpinvi`](https://github.com/econcz/stata-tmpinvi) a wrapper with pre- and postestimation options for data in memory.

## Methods

**Canonical form.** The unknowns are the cells of **X** stored row by row, **x** = vec(**X**ᵀ), *n* = *mp*. TMPinv solves an AP (TM) problem of [`clsp`](https://github.com/econcz/stata-clsp):

- the constraint rows **C** are the row and column totals; for *i* = *j* = 1, **C** = \[**I**ₘ ⊗ **1**ₚᵀ \\ **1**ₘᵀ ⊗ **I**ₚ\], and grouped totals (*i*, *j* &gt; 1) sum *i* consecutive rows or *j* consecutive columns;
- the right-hand side **b** stacks the row totals (`brow()`), the column totals (`bcol()`) and the known values (`bval()`) of the model rows **M** (`model()`), which select the known cells;
- `zerodiagonal` adds the soft model rows *x*ₖₖ = 0, whereas `exactdiagonal` fixes the diagonal cells at zero by bounds;
- signed slacks (`slackvars()`) make a total an inequality on its feasible side.

**The estimator.** CLSP solves the canonical system in two steps:

1. **Step 1** finds the best least-squares fit of the totals and known cells: the minimum-norm pseudoinverse solution or, with bounds on the cells or signed slacks, a bounded least-squares solution (bounded-variable least squares, BVLS) on the retained system **A**ₖ, i.e. **AZ** with the singular values below the cutoff `rcond()` set to zero.
2. **Step 2** (unless `nofinal`) keeps this fit and selects, among all tables that attain it, the one closest to the unbounded pseudoinverse estimate **ẑ**₀ (`e(zhat0)`) in a Lasso, Ridge or Elastic Net sense (*α*), subject to the bounds.

The properties that matter most in practice:

- **Soft totals, exact bounds.** The totals, the known values and the rows of `zerodiagonal` are least-squares rows: in an inconsistent system, they are traded off against each other, although an individual row may still be met exactly. Only the bounds on the cells and the signs of the slacks are exact; a hard-constraint mode is not implemented.
- **ρ and residual.** *ρ* (`e(rho)`) is the smallest residual of the retained system **A**ₖ under the bounds; *ρ* = 0 means feasibility within this numerical rank, not that the totals hold exactly. `e(residual)` is the residual on the original rows; it equals *ρ* up to solver accuracy unless singular values were discarded.
- **α.** All values of *α* attain the same *ρ*; the default *α* = 1 (Ridge) gives the minimum-norm table for **Z** = **I**, *α* = 0 (Lasso) a table with the smallest L1 deviation from the anchor (not necessarily unique; see [Examples](#examples)). Without active bounds or signed slacks, Step 2 returns the Step 1 estimate for every *α*.
- **Defaults and working set.** `rcond(0)` is the cutoff √(max(rows, columns)·*ε*); the condition numbers use `condtolerance()`, not `rcond()`. `e(n_fixed)` counts the final working set of Step 1, not the cells at a bound.

The solvers, the verification of Step 2, the fallbacks and the diagnostics are those of [`clsp`](https://github.com/econcz/stata-clsp); see [Methods](https://github.com/econcz/stata-clsp) in [`clsp`](https://github.com/econcz/stata-clsp).

**Reduced model.** For large tables, **X** can be split into contiguous blocks of (*r* − 1) × (*c* − 1) cells, given as *string* = **r c** instead of **full**. The blocks are fitted by block-coordinate (Gauss-Seidel) sweeps: in each sweep, every block is fitted by CLSP to the row and column totals net of the other blocks, with its known cells and bounds.

- **Start.** The sweeps start from the minimum-norm fit of the totals, with the known values inserted and the bounds applied.
- **Stopping.** The sweeps stop when the change of every cell between two sweeps is at most `tolerance()` times its own scale, the larger of |*x*ᵢⱼ| and the terms |*b*ₖ| + Σ|*x*| of its smallest row, column or known value, plus a rounding floor 30·*ε*·max(‖**b**‖₂, max|*x*|) (**b**: the totals and the known values), or at `sweeplimit()`, with a note; `e(sweeps)` reports their number. A tolerance of the largest cell, `tolerance()`·max|**X**| (until version 2.0.0), stopped the 4 × 4 table diag(10⁸, 1, 1, 1), with its diagonal known, **x** ≥ 0 and blocks **3 3**, after 22 sweeps at 0.40 on the diagonal instead of 1, while the unit cells still moved by 0.3 per sweep.
- **Slow contraction.** While the last three sweeps contract steadily by a factor *q* (0.5 ≤ *q* &lt; 1), a change within tolerance can still leave a distance of about *q*/(1 − *q*) times it to the fit, so that the change times *q*/(1 − *q*) must meet the rule; the table is then extrapolated along the last sweep by *q*/(1 − *q*) (clipped to the bounds), the extrapolation is undone if the next sweep changes the table more than the last one did, and the sweep from it does not end the sweeps.
- **Number of sweeps.** It depends on the problem (a few to a few dozen in the examples). The tolerances scale with the cells, the totals and the known values, so that the units of the table hardly change it (the 4 × 4 table above takes 27 sweeps in units of 10⁻⁹, 1 and 10⁶).
- **Check.** When the sweeps stop, every total and known value of the table is compared with its tolerance, √`tolerance()` times its terms (as the row check of CLSP) plus 4 times the tolerances of the stopping rule of its cells. If one is unmet while the row and column totals agree (their sums differ by at most the smallest tolerance of a total), a note is displayed: known values or bounds conflict with the totals, or the sweeps stopped far from the fit. Totals that disagree cannot be met by any table, and their least-squares fit, as in the full model, is not noted.
- **Convergence results.** `e(converged)` is **1** if the sweeps met the stopping rule, every block fit of the last sweep converged and no cell was replaced; it does not cover the totals and known values (an inconsistent table also converges). `e(check_change)` is the stopping criterion of the last sweep (the largest change of a cell in units of its tolerance, times *q*/(1 − *q*) of a slow contraction), and `e(check_residual)` the largest residual of a total or known value of `e(X)` in units of its tolerance (≤ 1: met).
- **Convergence.** If every block keeps the nonzero singular directions needed for its least-squares update, the sweeps converge toward a least-squares fit of the full problem, but not necessarily toward the minimum-norm (Step 2) solution of the full model.
- **Partition.** `rcond()` is applied to the singular values of each block separately, so that the result depends on the partition.
- **Restrictions.** **M** must consist of rows of the identity matrix; `slackvars()` is ignored (with a note); grouped totals (*i*, *j* &gt; 1) and, with more than one block, `r()` &gt; 1 are errors.
- **Results.** `e(X)` is the table after the last sweep; the CLSP results in `e()` refer to the block `e(model_i)` of the last sweep.

**After the fit.** With `symmetric`, the table is averaged with its transpose, (**X** + **X**ᵀ)/2: for a symmetric problem (`brow()` = `bcol()`, symmetric known values and bounds), the average is again a least-squares fit, but, like the sweeps, not necessarily the one of the full model. `e(check_residual)` describes the symmetrized table (which can miss a known value whose mirror cell differs, as in the full model), the note of the check the table of the sweeps. The cells of a full or block model whose Step 1 did not converge (`e(step1)` *not converged*) and the cells outside their bounds by more than `tolerance()` (with their mirror cells under `symmetric`) are set to `replacevalue()` and marked in `e(replaced)`, unless `keepestimates` is specified.

## Postestimation

Row-deletion correlogram: the total RMSA of the constraint rows and the effect of deleting each of them:<br>`tmpinv estat corr` \[`,` *options*\]

| Option | Description |
|:---|:---|
| <code><ins>red</ins>uced(<i>#</i>)</code> | Position of the block of a reduced model to use, loaded into `e()`; a negative position counts from the last block (default **-1**, the last block, also after a replay with another **reduced()**). |
| `reset` | Recompute the diagnostics instead of replaying the stored results. |
| <code><ins>thresh</ins>old(<i>real</i>)</code> | If positive, limit the output to the constraint rows with **e(rmsa_i)** ≥ <b>threshold(</b>***real***<b>)</b>. |
| `bar` | Display a vertical bar chart of **e(rmsa_i)** or of the stored result named in <b>matrix(</b>***string***<b>)</b>. For a matrix, a panel of bar charts is produced, with the number of columns set by **ncols(**<b><i>#</i></b><b>)</b>. Mutually exclusive with **hbar**. |
| `hbar` | Display a horizontal bar chart, as **bar**. Mutually exclusive with **bar**. |
| <code><ins>mat</ins>rix(<i>string</i>)</code> | Stored result in e() to graph (default **rmsa_i**). Requires **bar** or **hbar**. |
| <code><ins>ncol</ins>s(<i>#</i>)</code> | Number of columns of the graph panel for a matrix (default **1**). Requires **bar** or **hbar**. |

Bootstrap or Monte Carlo t-test for the mean of the NRMSE:<br>`tmpinv estat ttest` \[`,` *options*\]

| Option | Description |
|:---|:---|
| <code><ins>red</ins>uced(<i>#</i>)</code> | Position of the block of a reduced model to use, loaded into `e()`; a negative position counts from the last block (default **-1**, the last block, also after a replay with another **reduced()**). |
| `reset` | Draw a new sample instead of replaying the stored results. |
| <code><ins>sample</ins>size(<i>#</i>)</code> | Size of the sample of NRMSE values under H₀ (default **50**). |
| <code>seed(<i>#</i>)</code> | Random seed (default `e(seed)`, initially **123456789**). |
| <code><ins>dist</ins>ribution(<i>string</i>)</code> | Distribution of the simulated **b**: **normal** (standard), **uniform** (on \[−1, 1)) or **laplace** (scale 1) (default **normal**). Used with **simulate**. |
| <code><ins>part</ins>ial</code> | Test the partial NRMSE: in the simulation, the entries of **b**\_C are kept and those of **b**\_M are simulated. |
| <code><ins>sim</ins>ulate</code> | Monte Carlo test: refit the model with simulated right-hand sides **b**. Otherwise, the fitted residuals are resampled (bootstrap) without re-estimation. |
| <code><ins>l</ins>evel(<i>#</i>)</code> | Confidence level (default **95**). |

The results of the test are those of `ttesti` and are stored in `r()`.

Choice of *α* by *K*-fold cross-validation over the model rows (the known cells) of the full model or of a block:<br>`tmpinv estat cvalpha` \[`,` *options*\]

| Option | Description |
|:---|:---|
| <code><ins>red</ins>uced(<i>#</i>)</code> | Position of the block of a reduced model to use, loaded into `e()`; a negative position counts from the last block (default **-1**, the last block, also after a replay with another **reduced()**). |
| <code>alphas(<i>numlist</i>)</code> | Candidate values of *α* in \[**0**, **1**\] (default **0 0.25 0.5 0.75 1**). |
| <code>folds(<i>#</i>)</code> | Number of folds, at least **2** (default **5**). |
| <code>seed(<i>#</i>)</code> | Random seed (default `e(seed)`). |

The rows of **M** are split at random into folds; the rows of **C** are never held out. For each fold and candidate, the model is refitted without the held-out rows, and the root mean squared prediction error (RMSE) of their values is recorded. The largest valid *α* (*α* = 1 if it is a candidate) is selected if its mean RMSE lies within the tie tolerance of the smallest one; otherwise, the *α* with the smallest mean RMSE is selected (see [Methods in clsp](https://github.com/econcz/stata-clsp)). The model is not changed: to apply the best *α*, rerun `tmpinv` with **alpha()**.

The result is not informative (best *α* = 1) if there are no or too few known cells, **nofinal** is specified, no bounds or slack signs are active under a diagonal **Z**, all candidates give the same mean RMSE or fewer than two candidates are valid. The results are stored in `r(cv)` (columns **alpha**, **cv_rmse_mean**, **cv_rmse_sd** and **valid**), `r(best)`, `r(informative)` and `r(reason)`.

## Remarks

`tmpinv` requires a Python 3 installation (Python 3.11 or later) set with `python set exec`; see `python`. A pure Stata alternative, which solves Step 2 for *α* = 1 without a convex-programming solver, is [`tmpinvl2`](https://github.com/econcz/stata-tmpinvl2); a wrapper with pre- and postestimation options is [`tmpinvi`](https://github.com/econcz/stata-tmpinvi).

For reproducibility across platforms, all CLSP implementations compute the condition numbers from the singular values above the relative cutoff `condtolerance()`·*σ*ₘₐₓ.

The same estimator is available in Python ([pytmpinv](https://pypi.org/project/pytmpinv/)), R ([rtmpinv](https://cran.r-project.org/package=rtmpinv)), Julia ([TMPinv.jl](https://github.com/econcz/TMPinv.jl), a port of rtmpinv) and MATLAB ([mtmpinv](https://github.com/econcz/mtmpinv), which needs the Optimization Toolbox only for *α* &lt; 1). The MATLAB package is also on [MATLAB Central File Exchange](https://www.mathworks.com/matlabcentral/fileexchange/185405-mtmpinv) and, as `matlab-mtmpinv`, in the conda channel `ilyabolotov`. Like this command, the Julia and MATLAB ports follow the CLSP 5.1 methodology; their READMEs contain similar examples with their output (examples with random data differ by the random-number generator).

## Examples

```stata
* AP (TM), based on a symmetric input-output table, with 10% of
* known values
clear
local seed = 123456789
set   seed  `seed'

* sample (dataset)
local m      = 20
local p      = 20
mata: X_true =     rnormal(`m', `p',  0,  1 )
mata: X_true =         abs( X_true + X_true') / 2.0
mata:            st_matrix("X_true", X_true)
mata: P      =       order(runiform(`m' * `p', 1), 1)
mata: idx    = (1::(`m' * `p'))[P][1..floor(0.1 * (`m' * `p'))]

* model
mata: M      = I(`m' * `p')[idx,.]
mata:            st_matrix("M",    M    )
mata: b_row  =  quadrowsum(X_true)
mata:            st_matrix("brow", b_row)
mata: b_col  =  quadcolsum(X_true)'
mata:            st_matrix("bcol", b_col)
mata: b_val  =        vec(X_true')[idx,.]
mata:            st_matrix("bval", b_val)
local l      = 0
local u      = .
local LHS    "brow(brow) bcol(bcol) bval(bval) model(M) sym"
quiet tmpinv full,  `LHS' lower(`l') upper(`u') r(1) alpha(1.0)

* results
display "true X:"
matlist X_true, nohalf
display "X_hat: "
matlist e(X), nohalf
mata: ss_res = sum((st_matrix("X_true")  - st_matrix("e(X)"))         :^2)
mata: ss_tot = sum((st_matrix("X_true") :- mean(st_matrix("X_true"))) :^2)
mata: st_numscalar("r2_user", 1 - ss_res/ss_tot)
di as res %-32s "R2_user_defined:" %5.4f r2_user
estat ttest, samplesize(30) seed(`seed')

* AP (TM), based on a trade matrix, with a zero diagonal and 20% of
* known values, as a reduced model of (20, 20), as in Example 4 of the
* pytmpinv README
clear
local seed = 123456789
set   seed  `seed'

* sample (dataset)
local m      = 40
local p      = 40
mata: X_true = abs(rnormal(`m', `p',  0,  1))
mata:                _diag(X_true, 0)
mata:            st_matrix("X_true", X_true)
mata: P      =       order(runiform(`m' * `p', 1), 1)
mata: idx    = (1::(`m' * `p'))[P][1..floor(0.2 * (`m' * `p'))]

* model
mata: M      = I(`m' * `p')[idx,.]
mata:            st_matrix("M",    M    )
mata: b_row  =  quadrowsum(X_true)
mata:            st_matrix("brow", b_row)
mata: b_col  =  quadcolsum(X_true)'
mata:            st_matrix("bcol", b_col)
mata: b_val  =        vec(X_true')[idx,.]
mata:            st_matrix("bval", b_val)
local l      = 0
local u      = .
local LHS    "brow(brow) bcol(bcol) bval(bval) model(M) exactdiagonal"
quiet tmpinv 20 20, `LHS' lower(`l') upper(`u') r(1) alpha(1.0)

* results
display "sweeps = " e(sweeps) ", converged = " e(converged) ", change = " %6.4f e(check_change) ", residual = " %6.4f e(check_residual)
display "true X:"
matlist X_true, nohalf
display "X_hat: "
matlist e(X), nohalf
mata: ss_res = sum((st_matrix("X_true")  - st_matrix("e(X)"))         :^2)
mata: ss_tot = sum((st_matrix("X_true") :- mean(st_matrix("X_true"))) :^2)
mata: st_numscalar("r2_user", 1 - ss_res/ss_tot)
di as res %-32s "R2_user_defined:" %5.4f r2_user
estat ttest, samplesize(30) seed(`seed')

* AP (TM) 3 x 3 with known row and column sums: lower, upper and
* cell-specific bounds
clear
matrix brow = (1 \ 10 \ 10)
matrix bcol = (1 \ 10 \ 10)
quiet tmpinv full, brow(brow) bcol(bcol)
matlist e(X), format(%9.4f) nohalf
quiet tmpinv full, brow(brow) bcol(bcol) lower(0)
matlist e(X), format(%9.4f) nohalf
display "step1: " e(step1) ", rho = " %6.4f e(rho)
quiet tmpinv full, brow(brow) bcol(bcol) lower(0 0 0 0 0 0 0 0 5) upper(. . . . 4.5 . . . 5)
matlist e(X), format(%9.4f) nohalf
display "step1: " e(step1) ", rho = " %6.4f e(rho)
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) upper(4.6)
matlist e(X), format(%9.4f) nohalf
display "step1: " e(step1) ", rho = " %6.4f e(rho) ", residual = " %6.4f e(residual)

* AP (TM) 3 x 3 with x >= 0: a zero diagonal as soft model rows vs.
* exact zeros via bounds
matrix brow = (10 \ 1 \ 1)
matrix bcol = (10 \ 1 \ 1)
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) zerodiagonal
matlist e(X), format(%9.4f) nohalf
display "zerodiagonal: rho = " %6.4f e(rho)
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) exactdiagonal
matlist e(X), format(%9.4f) nohalf
display "exactdiagonal: rho = " %6.4f e(rho)

* AP (TM) 5 x 5 trade matrix with a zero diagonal and feasible totals
set seed 42
mata: X_true = (2 * runiform(5, 5)) :* (1 :- I(5)); st_matrix("X_true", X_true)
mata: st_matrix("brow", rowsum(X_true)); st_matrix("bcol", colsum(X_true)')
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) exactdiagonal
mata: diagonal(st_matrix("e(X)"))'
display "residual = " %8.1e e(residual)

* AP (TM) 3 x 3 with inconsistent totals (row sums: 21, column sums: 22)
* (with x >= 0, the Lasso table, alpha = 0, is one of many tables with
* the same, smallest L1 distance to the anchor, also attained by the
* Elastic Net and Ridge tables, and the solver returns one of them)
matrix brow = (1 \ 10 \ 10)
matrix bcol = (1 \ 10 \ 11)
quiet tmpinv full, brow(brow) bcol(bcol) alpha(1)
display "unbounded: rho = " %6.4f e(rho) ", final = " e(final_status) ", solver = " e(solver)
matlist e(X), format(%9.4f) nohalf
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) alpha(0)
display "x >= 0, alpha = 0: rho = " %6.4f e(rho) ", final = " e(final_status) ", solver = " e(solver)
matlist e(X), format(%9.4f) nohalf
mata: printf("L1 distance to the anchor = %6.4f\n", sum(abs(st_matrix("e(z)") - st_matrix("e(zhat0)"))))
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) alpha(0.5)
display "x >= 0, alpha = 0.5: rho = " %6.4f e(rho) ", final = " e(final_status) ", solver = " e(solver)
matlist e(X), format(%9.4f) nohalf
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) alpha(1)
display "x >= 0, alpha = 1: rho = " %6.4f e(rho) ", final = " e(final_status) ", solver = " e(solver)
matlist e(X), format(%9.4f) nohalf
mata: printf("L1 distance to the anchor = %6.4f\n", sum(abs(st_matrix("e(z)") - st_matrix("e(zhat0)"))))

* AP (TM) 5 x 5 with x >= 0 and 6 noisy known values (an inconsistent
* system), followed by the results
clear
set seed 4
mata: X_true = 3 * runiform(5, 5); X_true = X_true :* (runiform(5, 5) :>= 0.3)
mata: idx = order(runiform(25, 1), 1)[1..6]; M = I(25)[idx, .]
mata: st_matrix("M", M); st_matrix("bval", M * vec(X_true') + 0.3 * rnormal(6, 1, 0, 1))
mata: st_matrix("brow", rowsum(X_true)); st_matrix("bcol", colsum(X_true)')
quiet tmpinv full, brow(brow) bcol(bcol) bval(bval) model(M) lower(0)
matlist e(X), format(%9.4f) nohalf
display "rho = " %6.4f e(rho) ", residual = " %6.4f e(residual) ", rank = " e(rank)
display "step1: " e(step1) ", rho: " e(rho_source) ", final: " e(final_status) ", solver: " e(solver)
display "kkt_error = " %8.1e e(kkt_error) ", bound_error = " %8.1e e(bound_error) ", eq_error = " %8.1e e(eq_error)
tmpinv
estat ttest, samplesize(30) seed(4) partial

* AP (TM) 3 x 3 symmetric table with an asymmetric cell-specific bound:
* replacevalue() and keepestimates
matrix brow = (3 \ 5 \ 4)
matrix bcol = (3 \ 5 \ 4)
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) upper(. 0.1 . . . . . . .) symmetric
matlist e(X), format(%9.4f) nohalf
matlist e(replaced), nohalf
quiet tmpinv full, brow(brow) bcol(bcol) lower(0) upper(. 0.1 . . . . . . .) symmetric keepestimates
matlist e(X), format(%9.4f) nohalf
```

## Stored results

`tmpinv` stores the following in `e()`:

**Scalars**

| Result | Description |
|:---|:---|
| `e(N)` | number of observations in `e(sample)` |
| `e(r)` | number of refinement iterations performed in Step 1 |
| `e(rcond)` | relative cutoff on the singular values (**0** – the default cutoff, **-1** – the tolerance) |
| `e(tolerance)` | tolerance of the estimator |
| `e(alpha)` | weight *α* of the Step 2 objective |
| `e(rank)` | effective rank of **AZ**, i.e. the rank of **A**ₖ |
| `e(rho)` | *ρ* = ‖**b** − **w**\*‖₂, the smallest residual norm of the retained system **A**ₖ under the bounds (missing with **nofinal**) |
| `e(residual)` | residual norm ‖**b** − **Az**‖₂ on the original **A** |
| `e(kappaC)` | condition number of \[**C**, **S**, **0**\] |
| `e(kappaB)` | condition number of **A**\[**C**, **S**, **0**\]⁺ |
| `e(kappaA)` | condition number of **A** |
| `e(rmsa)` | total RMSA of the constraint rows (after `estat corr`) |
| `e(r2_partial)` | R² of the model rows **M** |
| `e(nrmse)` | NRMSE of all rows of **A** |
| `e(nrmse_partial)` | NRMSE of the model rows **M** |
| `e(slack_sign)` | **1** if the slacks of **S** are non-negative, **0** otherwise |
| `e(scale)` | **1** if the columns of **AZ** are equilibrated, **0** otherwise |
| `e(n_fixed)` | number of components of **z** in the final working set of Step 1, i.e. fixed at a bound; it is not the number of binding bounds, since a free component can also end at a bound |
| `e(kkt_error)` | largest KKT violation of Step 1 (without bounds, of **ẑ**₀, unweighted) |
| `e(bound_error)` | largest bound violation of **z** |
| `e(eq_error)` | equality error ‖**A**ₖ**z** − **w**\*‖₂ of Step 2 (missing with **nofinal**) |
| `e(converged)` | reduced model: **1** if the sweeps met their stopping rule within **sweeplimit()**, every block fit of the last sweep converged and no cell was replaced, **0** otherwise (missing in the full model); the totals and the known values are not part of it (see `e(check_residual)`) |
| `e(check_change)` | reduced model: the stopping criterion of the last sweep, the largest change of a cell in units of its tolerance, times *q*/(1 − *q*) of a slow contraction (≤ 1: settled; missing in the full model) |
| `e(check_residual)` | reduced model: the largest residual of a total or known value of `e(X)` in units of its tolerance (≤ 1: met; missing if a cell was replaced and in the full model) |

> (the scalars and macros of the CLSP model and all matrices except `e(X)` and `e(replaced)` refer to the full model or to the block `e(model_i)`; `e(sweeps)`, `e(converged)`, `e(check_change)` and `e(check_residual)` to the whole table)

**Macros**

| Result | Description |
|:---|:---|
| `e(cmdline)` | command as typed |
| `e(cmd)` | `tmpinv` |
| `e(estat_cmd)` | program used to implement `estat` |
| `e(title)` | title of the estimation |
| `e(model_i)` | position of the block loaded into `e()` (**1** in the full model) |
| `e(model_n)` | number of blocks (**1** in the full model) |
| `e(sweeps)` | number of block sweeps of the reduced model (**.** in the full model) |
| `e(final)` | **True** if Step 2 was requested, **False** otherwise |
| `e(step1)` | status of Step 1: **converged**, **bvls fallback** or **not converged:** *reason* |
| `e(rho_source)` | source of **w**\*: **pinv**, **bvls** or **skipped** (with **nofinal**) |
| `e(final_status)` | status of Step 2: **optimal**, **optimal_inaccurate**, **skipped** or **fallback:** *reason* |
| `e(solver)` | solver of Step 2, e.g. **OSQP**, **CLARABEL** or **none (anchor feasible)** |
| `e(retry)` | reason of a retry with CLARABEL, or **None** |
| `e(polish)` | whether the Step 2 solution was polished, i.e. passed the checks of the exact solution, every row in its own terms (*α* = 1: on its active set; with a diagonal **Z**, every *α*: by the exact polish): **True**, **False** or **None** |
| `e(seed)` | random seed of `estat ttest` and `estat cvalpha` |
| `e(distribution)` | distribution of the simulated **b** in `estat ttest, simulate` |

**Matrices**

| Result | Description |
|:---|:---|
| `e(X)` | *m* × *p* estimate of the whole table |
| `e(replaced)` | *m* × *p* indicator of the cells of `e(X)` set to **replacevalue()** (**1**) or not (**0**) |
| `e(zhat0)` | unbounded Step 1 estimate **ẑ**₀ = **A**ₖ⁺**b**, the anchor of Step 2 |
| `e(zhat)` | Step 1 estimate **ẑ** |
| `e(z)` | final solution **z**; equals **ẑ** if Step 2 is skipped or falls back |
| `e(x)` | variable component **x** of **z** as a matrix of the full model or of the block |
| `e(y)` | slack component (**y**, **y**ᵣ) of **z** |
| `e(x_lb)` | lower bounds on the cells (missing if unbounded) |
| `e(x_ub)` | upper bounds on the cells (missing if unbounded) |
| `e(z_lower)` | lower sensitivity band of **z**, based on *κ*(**A**) |
| `e(z_upper)` | upper sensitivity band of **z**, based on *κ*(**A**) |
| `e(x_lower)` | lower sensitivity band of **x** |
| `e(x_upper)` | upper sensitivity band of **x** |
| `e(y_lower)` | lower sensitivity band of **y** |
| `e(y_upper)` | upper sensitivity band of **y** |

**Functions**

| Result | Description |
|:---|:---|
| `e(sample)` | marks estimation sample |

Hidden results, listed by `ereturn list, all`, hold the internal state: `e(iteration_limit)`, `e(r_max)`, `e(tol_v)`, `e(rmsa_failures)` and `e(nrmse_ttest_failures)`; the matrices `e(A)`, `e(rhs)`, `e(Z)`, `e(C_idx)`, `e(sv_discarded)`, `e(rmsa_i)`, `e(rmsa_d*)` and `e(nrmse_ttest)`; the fitted (block) models `e(tmpinv)` and the flag `e(full)`, from which `estat` and the replay reproduce the fit.

In addition, the following is stored in `r()` (the `r(rmsa_*)` matrices after `estat corr`):

**Macros**

| Result | Description |
|:---|:---|
| `r(inverse)` | type of the generalized inverse (**Moore-Penrose** or **Bott-Duffin**) |
| `r(x_bounds)` | bounds on the cells as displayed in the summary |

**Matrices**

| Result | Description |
|:---|:---|
| `r(rmsa_i)` | summary statistics (min, max, mean, sd) of the RMSAᵢ after deleting each constraint row |
| `r(rmsa_dkappaC)` | summary statistics of the changes of `e(kappaC)` after deleting each constraint row |
| `r(rmsa_dkappaB)` | summary statistics of the changes of `e(kappaB)` after deleting each constraint row |
| `r(rmsa_dkappaA)` | summary statistics of the changes of `e(kappaA)` after deleting each constraint row |
| `r(rmsa_dnrmse)` | summary statistics of the changes of `e(nrmse)` after deleting each constraint row |
| `r(rmsa_dzhat)` | summary statistics of the changes of `e(zhat)` (L2 norm) after deleting each constraint row |
| `r(rmsa_dz)` | summary statistics of the changes of `e(z)` (L2 norm) after deleting each constraint row |
| `r(rmsa_dx)` | summary statistics of the changes of `e(x)` (L2 or Frobenius norm) after deleting each constraint row |
| `r(z_lower)` | summary statistics of the lower sensitivity band of **z** |
| `r(z_upper)` | summary statistics of the upper sensitivity band of **z** |
| `r(x_lower)` | summary statistics of the lower sensitivity band of **x** |
| `r(x_upper)` | summary statistics of the upper sensitivity band of **x** |
| `r(y_lower)` | summary statistics of the lower sensitivity band of **y** |
| `r(y_upper)` | summary statistics of the upper sensitivity band of **y** |

The results in `r()` are updated when the command is replayed and are replaced by any later r-class command, including `estat corr`, `estat ttest` and `estat cvalpha`.

## Warnings and troubleshooting

`tmpinv` displays the warnings of **pytmpinv** and **pyclsp** (Python *RuntimeWarning*s and *UserWarning*s) as notes (`note: ...`) and their input errors as error messages. The estimates are still returned after a note. The outcome is recorded in `e(step1)` and `e(final_status)`, together with the achieved errors `e(kkt_error)`, `e(bound_error)` and `e(eq_error)`.

A fit is usable as intended if `e(step1)` is *converged* or *bvls fallback* and `e(final_status)` does not start with *fallback*.

The notes, their meaning and remedies:

**note: User-provided S is ignored in the reduced model.**

`slackvars()` was specified with a reduced model. *Remedy:* fit the full model to use signed slacks.

**note: Reduced model: the block sweeps did not converge in … sweeps (largest change of a cell … times its tolerance…); increase sweep_limit.**

The last table is returned (`e(converged)` = **0**); it may not reproduce the totals. The change is reported in units of the tolerance of the cell (and times *q*/(1 − *q*) of a slow contraction). *Remedy:* increase `sweeplimit()` or use larger blocks.

**note: Reduced model: after … sweeps, a total or known value of the table is unmet by … times its tolerance, although the row and column totals agree (…); compare with the full model.**

Known values or bounds that conflict with the totals, or sweeps that stopped far from the fit (`e(check_residual)` &gt; 1). *Remedy:* compare with the full model (**full**), whose least-squares fit shows whether the data conflict.

**note: Bounded least-squares active set did not converge (&lt;reason&gt;); using scipy BVLS**

The active-set method of the bounded Step 1 cycled (*cycle*), reached `iterationlimit()` passes (*iteration_limit*) or failed the KKT verification (*KKT error … &gt; tol_g = …*). `scipy.optimize.lsq_linear` solved the same problem, and its solution passed the same verification; `e(step1)` is *bvls fallback*. *Remedy:* usually none, since the result is a verified bounded least-squares solution. If the note occurs often, equilibrate the columns (`scale`) or, for *iteration_limit*, increase `iterationlimit()`.

**note: Bounded least-squares active set did not converge (&lt;reason&gt;; scipy BVLS: &lt;error&gt;); the last feasible estimate is kept**

Both methods failed. `e(zhat)` is the last feasible point of the active-set method: it satisfies the bounds but is not a verified minimizer. `e(step1)` is *not converged: &lt;reason&gt;*, and `e(kkt_error)` reports its KKT violation. Step 2 is still run, but its target **w**\* is then not the bounded least-squares fit. *Remedy:* do not use the estimate as a least-squares solution; equilibrate the columns with `scale` (or rescale the columns and the bounds before the fit) or discard near-null directions with a larger `rcond()`.

**note: Step 2 failed (&lt;reason&gt;); falling back to zhat**

The solution of Step 2 was not accepted: the solver raised an error, returned a status other than *optimal* or *optimal_inaccurate* or failed the verification (*verification failed: …* or, for the check of the returned solution, *final verification failed: …*). With the default solver for *α* = 1 (OSQP), this happens only after a retry with CLARABEL. The Step 1 estimate is returned (`e(z)` = `e(zhat)`), `e(final_status)` is *fallback: &lt;reason&gt;*, and `e(residual)` is that of **ẑ**.

*Remedy:* the Step 1 estimate remains a (bounded) least-squares solution, and only the selection by *α* is lost. Try `scale`, another solver (`solver(clarabel)`, `solver(ecos)` or `solver(scs)`) or solver options in `cvxopt()`. Without active bounds or signed slacks and with a diagonal **Z**, Step 2 does not change **ẑ**, and `nofinal` skips it.

The notes of `estat corr`, `estat ttest` and `estat cvalpha` are those of [clsp](https://github.com/econcz/stata-clsp). Invalid inputs (e.g. totals of the wrong length, `model()` without `bval()`, malformed bounds, an invalid specification of the reduced model or `symmetric` for a non-square table) stop with an error message that names the problem.

## Limitations

- **Soft totals and known values.** The totals, the known values and the rows of `zerodiagonal` are least-squares rows: in an inconsistent system, they are traded off against each other and are in general not met exactly, although an individual row may still be met exactly. Exact restrictions are available only as bounds (non-negativity, upper limits, fixed cells by equal bounds, `exactdiagonal`); signed slacks (`slackvars()`) make a total an inequality only on its feasible side.
- **Reduced model.** If every block keeps the nonzero singular directions needed for its least-squares update (as with the default cutoff), the sweeps converge toward a least-squares fit of the full problem, but not necessarily toward the minimum-norm (Step 2) solution of the full model, so that the estimate differs from the full-model estimate when the least-squares solution is not unique.

  A cutoff `rcond()` applies to the singular values of each block separately, so that the sweeps then fit another objective than the full model with the same cutoff, and the result depends on the partition `reduced()`. The tolerances of the sweeps scale with the cells, the totals and the known values, so that the units of the table hardly change the number of sweeps. The convergence is linear and can be slow (one CLSP fit per block and sweep): the stopping rule allows for a slow contraction, the extrapolation shortens it, reaching `sweeplimit()` issues a note, and a total or known value left unmet although the totals agree issues another (`e(check_residual)`).

  The model rows must select cells; signed slacks and grouped totals (*i*, *j* &gt; 1) and, with more than one block, `r()` &gt; 1 are not supported; the stored diagnostics refer to the block fits of the last sweep only (`e(model_i)`, `e(model_n)`).
- **Symmetrization after the fit.** `symmetric` averages the estimate with its transpose after the fit: asymmetric bounds can then be violated (the cells concerned are set to `replacevalue()`), and known cells are preserved only if their mirror cells are known with the same values.
- **Step 2 needs active bounds.** Without bounds (and signed slacks), Step 2 returns the Step 1 estimate for every *α*.
- **Heuristic diagnostics.** The t-tests, the sensitivity bands and the correlogram are heuristic diagnostics without statistical coverage (see [Limitations](https://github.com/econcz/stata-clsp) in [`clsp`](https://github.com/econcz/stata-clsp)).
- **Dense matrices.** All matrices are dense, and the number of unknowns is *mp*: the canonical matrix of a full model has (*m* + *p* + *l*) × *mp* entries, and its singular value decomposition and the (*mp*) × (*mp*) projector **Z** are computed and stored. The Python implementation needs about 0.3 s and 20 MB for a 40 × 40 table and 4 s and 328 MB for an 80 × 80 table (`lowerbound(0)`); larger tables require the reduced model or another method.

## What's new in version 2.1.0

Version 2.1.0 follows **pytmpinv** 5.1.0 and **pyclsp** 5.1.0, which it requires (componentwise tolerances, connected blocks and range-safe norms of CLSP; see their changelogs):

- reduced model: the sweeps stopped when the largest change of a cell was below **tolerance()**·max|**X**|, a tolerance of the largest cell, so that small cells next to large ones could stop far from the fit, converged and without a note (the 4 × 4 table diag(10⁸, 1, 1, 1) with its diagonal known, **x** ≥ 0 and blocks **3 3** stopped after 22 sweeps at 0.40 on the diagonal instead of 1). The sweeps now stop when the change of every cell is at most **tolerance()** times its own scale plus a rounding floor and, while they contract steadily by a factor *q*, when the change times *q*/(1 − *q*) is; such a contraction is extrapolated along the last sweep. The table above is now met to 2·10⁻⁹ after 27 sweeps, and Example 4 of the **pytmpinv** README takes 11 sweeps instead of 31;
- reduced model: when the sweeps stop, every total and known value is checked, and a note is displayed if one is unmet while the row and column totals agree; the note at **sweeplimit()** reports the largest change of a cell in units of its tolerance;
- new stored results `e(converged)`, `e(check_change)` and `e(check_residual)` (missing in the full model), displayed in the summary of a reduced model below the number of sweeps;
- `lowerbound()`, `upperbound()` and `replacevalue()` keep the numbers as typed, at full double precision; read as a *numlist*, they were rounded to 13 significant digits (a fixed bound of 1866501084.0716588 became 1866501084.072, and another unknown of the same fit moved by 10⁻³); ranges such as **0/5** are expanded as before;
- documentation: the Lasso table (*α* = 0) of the example with inconsistent totals is one of many tables with the same, smallest L1 distance to the anchor (also attained by the Elastic Net and Ridge tables), and the solver returns one of them.

## What's new in version 2.0.0

Version 2.0.0 follows the CLSP 5.0 methodology of **pytmpinv** 5.0.0 and **pyclsp** 5.0.0, which it requires:

- the bounds on the cells are enforced exactly by CLSP (block-wise in the reduced model) instead of being repaired afterwards; **replacevalue()** is a safeguard for non-converged blocks and violations after symmetrization, with the replaced cells marked in the new `e(replaced)`, and the new **keepestimates** disables it;
- a single value of **lowerbound()** or **upperbound()** applies to all cells also when the other bound is given per cell (it bounded only the first cell);
- the reduced model is estimated by block-coordinate (Gauss-Seidel) sweeps (new **sweeplimit()** and `e(sweeps)`), so that the reduced solution is fitted to the row and column totals of the full table;
- new options **exactdiagonal**, **noslacksign** (the slacks of **S** are non-negative by default), **scale** and **solver()**; **alpha()** takes a single value, and *α* is chosen by cross-validation with the new `estat cvalpha`;
- new stored results of the CLSP model: `e(rank)`, `e(rho)`, `e(residual)`, `e(zhat0)`, `e(x_lb)`, `e(x_ub)`, the statuses of both steps and the achieved errors;
- the fitted (block) models are stored in `e()`, so that `estat` reproduces them exactly and keeps the results of `estat corr` and `estat ttest` for each block;
- **if**, **in** and `by` were not applied to the data passed to **pytmpinv** (the whole dataset was used); this is fixed;
- an unknown option produces an error instead of being ignored, an invalid **cvxopt()** a Stata error instead of a Python traceback, and `estat ttest` without a finite NRMSE sample (e.g. no **model()** rows) only the note of **pyclsp** instead of the error "no observations".

## Author

**Ilya Bolotov**<br>Prague University of Economics and Business<br>Prague, Czech Republic<br>[ilya.bolotov@vse.cz](mailto:ilya.bolotov@vse.cz)

Thanks for citing this software and my works on the topic:

> Bolotov, I. (2026). TMPINV: Stata module solving Tabular Matrix Problems via Pseudoinverse Estimation (TMPinv) is a modular two-step estimator for solving underdetermined, ill-posed, or structurally constrained allocation problems using least-squares and convex optimization. Available from <https://ideas.repec.org/c/boc/bocode/s459131.html>.

> Bolotov, I. (2025). CLSP: Linear Algebra Foundations of a Modular Two-Step Convex Optimization-Based Estimator for Ill-Posed Problems. Mathematics, 13(21), 3476. Available from <https://doi.org/10.3390/math13213476>.

## License

GNU General Public License, version 3 (GPL-3.0-only). See [LICENSE](LICENSE).
