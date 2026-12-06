*! version 2.1.0  05dec2026  I I Bolotov
program define tmpinv, eclass byable(recall)
	version 16.0
	/*
		tmpinv estimates Tabular Matrix Problems via Pseudoinverse Estimation
		(TMPinv) with the Python modules pytmpinv and pyclsp (5.1.0 or later).
		A table X, e.g. a transaction matrix or an input-output table, is
		estimated from its row and column totals, known cells and bounds on the
		cells by the two steps of CLSP: a pseudoinverse estimate with the bounds
		enforced exactly (BVLS), then a verified convex correction in a Lasso,
		Ridge or Elastic Net sense (alpha).

		A reduced model is estimated by block-coordinate (Gauss-Seidel) sweeps
		over contiguous blocks, whose convergence and check are stored in
		e(converged), e(check_change) and e(check_residual). The fitted (block)
		models are stored in e(tmpinv) for estat and for the replay of a block
		(reduced()).

		Author: Ilya Bolotov, MBA, Ph.D.
		Date: 5 December 2026
	*/
	tempname vars TMPinv warnings error
	// replay last result
	if replay() {
		if _by() {
			error 190
		}
		cap conf mat e(X)
		if _rc {
			di as err "results of tmpinv not found"
			exit 301
		}
		syntax, [REDuced(numlist int max=1 >=-`e(model_n)' <=`e(model_n)')]
		_update `reduced'							   // load the (block) fit
		_summary									   // print summary
		exit 0
	}
	// syntax
	syntax																	///
	[anything] [if] [in], [													///
		REDuced(int -1) BROW(string) BCOL(string) BVAL(string)				///
		Slackvars(string) MODel(string) i(int 1) j(int 1) ZERODiagonal		///
		EXACTdiagonal SYMmetric LOWERbound(string)                          ///
		UPPERbound(string) REPLACEvalue(string)                             ///
		KEEPestimates noSLACKSign SCALE SWEEPlimit(int 100) r(int 1)		///
		Z(name) RCOND(real 0) TOLerance(real -1) ITERationlimit(int 0)		///
		noFINAL																///
		alpha(numlist max=1 >=0 <=1) SOLVer(string) CVXopt(string asis)		///
		MISSingokay CONDTOLerance(real 1e-14) *								///
	]
	// check the options and convert them to arguments of tmpinv()
	if (`"`options'"' != "" & ! ustrregexm(`"`anything'"', "^estat", 1))      {
		di as err `"option `options' not allowed"'
		exit 198
	}
	loc options             `"`options'    reduced(`reduced')"'
	// bounds as typed, at full double precision
	_fullnumlist lowerbound   `"`lowerbound'"'
	_fullnumlist upperbound   `"`upperbound'"'
	_fullnumlist replacevalue `"`replacevalue'"' 1
	if           ustrregexm( `"`anything'"',       "^estat",     1)           {
		_estat `=ustrregexrf(`"`anything'"',       "^estat", "", 1)', `options'
		exit 0
	}
	else if      ustrregexm( `"`anything'"',       "\d+",        1)           {
		cap numlist          `"`anything'"',       int range(>=1) min(2) max(2)
		if _rc             == 125 {
			di as err                 "Each reduced block must be at "		///
									  "least (3, 3), i.e. 2×2 data blocks."
			exit 198
		}
		else if _rc {
			di as err                 "reduced must be a pair of whole "	///
									  "numbers (rows, columns), each ≥ 3."
			exit 198
		}
		loc      rm_list  =  "(" +											///
							  ustrregexra("`r(numlist)'", "\s+", ", ") + ")"
	}
	else    loc  rm_list  "None"
	if ("`slackvars'"                                        != "")           {
			   cap unab varlist :     `slackvars'
		if _rc cap conf mat           `slackvars'
		else       loc  slackvars     `varlist'
		if _rc                                                                {
			di as err                 "slackvars: `slackvars'"
			di as err                 "invalid varlist or matrix"
			exit 198
		}
	}
	if ("`model'"                                            != "")           {
			   cap unab varlist :     `model'
		if _rc cap conf mat           `model'
		else       loc  model         `varlist'
		if _rc                                                                {
			di as err                 "model: `model'"
			di as err                 "invalid varlist or matrix"
			exit 198
		}
	}
	if ("`brow'" == ""            |  "`bcol'"                == "")           {
		di as err                     "Both b_row and b_col must be provided."
		exit 198
	}
	if ("`brow'"                                             != "")           {
			   cap unab varlist :     `brow',      max(1)
		loc rc =   _rc
		if _rc cap conf mat           `brow'
		else       loc  brow          `varlist'
		if _rc     &  `rc' != 103 {
			di as err                 "brow: `brow'"
			di as err                 "invalid varname or matrix"
			exit cond(`rc' == 103, 103, 198)
		}
		else       if `rc' == 103 error 103
	}
	if ("`bcol'"                                             != "")           {
			   cap unab varlist :     `bcol',      max(1)
		loc rc =   _rc
		if _rc cap conf mat           `bcol'
		else       loc  bcol          `varlist'
		if _rc     &  `rc' != 103 {
			di as err                 "bcol: `bcol'"
			di as err                 "invalid varname or matrix"
			exit cond(`rc' == 103, 103, 198)
		}
		else       if `rc' == 103 error 103
	}
	if ("`bval'"                                             != "")           {
			   cap unab varlist :     `bval',      max(1)
		loc rc =   _rc
		if _rc cap conf mat           `bval'
		else       loc  bval          `varlist'
		if _rc     &  `rc' != 103 {
			di as err                 "bval: `bval'"
			di as err                 "invalid varname or matrix"
			exit cond(`rc' == 103, 103, 198)
		}
		else       if `rc' == 103 error 103
	}
	if (`i' <  1)                                                             {
		di as err "i must be a positive whole number."
		exit 198
	}
	if (`j' <  1)                                                             {
		di as err "j must be a positive whole number."
		exit 198
	}
	if ("`zerodiagonal'" != ""    &  "`exactdiagonal'"       != "")           {
		di as err "must specify either zerodiagonal or exactdiagonal option"
		exit 198
	}
	if ("`replacevalue'" != ""    &  "`keepestimates'"       != "")           {
		di as err "must specify either replacevalue() or keepestimates option"
		exit 198
	}
	if (`r' <  1 | `iterationlimit' <  0 | `sweeplimit'       <  1)           {
		di as err "r() and sweeplimit() must be at least 1, "				///
		          "iterationlimit() non-negative"
		exit 198
	}
	if ("`z'"                                                != "")         ///
	conf mat  `z'
	if ! (`rcond'     == -1 | (`rcond'     >= 0 & `rcond'     < 1))           {
		di as err "rcond() must be -1 or lie in [0,1)"
		exit 198
	}
	if ! (`tolerance' == -1 | (`tolerance' >  0 & `tolerance' < 1))           {
		di as err "tolerance() must be -1 or lie in (0,1)"
		exit 198
	}
	sca                 `vars'    = ""				   // markout [if] [in]
	foreach name in     `slackvars' `model' `brow' `bcol' `bval'              {
		cap conf var    `name'
		if ! _rc sca    `vars'    =   `vars' +  " `name'"
	}
	tempvar              touse
	mark                `touse'  `if' `in'
	if ("`missingokay'"  == ""                                 )			///
	markout             `touse'  `=   `vars''
	loc   _a       ", selectvar='`touse'', missingval=nan), dtype=float64"
	loc   S_array  "None"
	if  "`slackvars'"    != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`slackvars'"      )))) ///
			  st_local("S_array", "_(array(Data.get('`slackvars''  `_a'))");;
		mata: if (J(0,0,.)        !=      st_matrix("`slackvars'"        )) ///
			  st_local("S_array", "array(Matrix.get('`slackvars''      ))");;
	}
	loc   M_array  "None"
	if  "`model'"        != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`model'"          )))) ///
			  st_local("M_array", "_(array(Data.get('`model''      `_a'))");;
		mata: if (J(0,0,.)        !=      st_matrix("`model'"            )) ///
			  st_local("M_array", "array(Matrix.get('`model''          ))");;
	}
	loc   b_array1 "None"
	if  "`brow'"         != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`brow'"           )))) ///
			  st_local("b_array1","_(array(Data.get('`brow''       `_a'))");;
		mata: if (J(0,0,.)        !=      st_matrix("`brow'"             )) ///
			  st_local("b_array1","array(Matrix.get('`brow''           ))");;
	}
	loc   b_array2 "None"
	if  "`bcol'"         != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`bcol'"           )))) ///
			  st_local("b_array2","_(array(Data.get('`bcol''       `_a'))");;
		mata: if (J(0,0,.)        !=      st_matrix("`bcol'"             )) ///
			  st_local("b_array2","array(Matrix.get('`bcol''           ))");;
	}
	loc   b_array3 "None"
	if  "`bval'"         != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`bval'"           )))) ///
			  st_local("b_array3","_(array(Data.get('`bval''       `_a'))");;
		mata: if (J(0,0,.)        !=      st_matrix("`bval'"             )) ///
			  st_local("b_array3","array(Matrix.get('`bval''           ))");;
	}
	loc   zerodiagonal   =cond("`zerodiagonal'"!= "",        "True",		///
						  cond("`exactdiagonal'"!= "",     "'exact'", "False"))
	loc   symmetric      =cond("`symmetric'"   != "",        "True", "False")
	loc   lowerbound     =cond("`lowerbound'"  != "",                       ///
						  "[" + ustrregexra(ustrtrim("`lowerbound'"),		///
											"\s+", ", ") + "]",  "[None]")
	loc   upperbound     =cond("`upperbound'"  != "",                       ///
						  "[" + ustrregexra(ustrtrim("`upperbound'"),		///
											"\s+", ", ") + "]",  "[None]")
	loc   lowerbound     =ustrregexra("`lowerbound'", "\.[a-z]?(?=,|\])", "nan")
	loc   upperbound     =ustrregexra("`upperbound'", "\.[a-z]?(?=,|\])", "nan")
	loc   replacevalue   =cond("`keepestimates'"!= "",              "None",	///
						  cond("`replacevalue'" != "", "`replacevalue'", "nan"))
	loc   replacevalue   =cond(ustrregexm("`replacevalue'", "^\.[a-z]?$"),	///
												"nan",       "`replacevalue'")
	loc   slacksign      =cond("`slacksign'"   != "",       "False",  "None")
	loc   scale          =cond("`scale'"       != "",        "True", "False")
	loc   Z_array  "None"
	if  "`z'"            != ""                                                {
		mata: if (J(0,0,.)          !=    st_matrix("`z'"                )) ///
			  st_local("Z_array", "array(Matrix.get('`z''              ))");;
	}
	loc   rcond          =cond( `rcond'        >   0,     "`rcond'",		///
						  cond( `rcond'        <   0,        "True", "False"))
	loc   tolerance      =cond( `tolerance'    >   0, "`tolerance'",  "None")
	loc   iterationlimit =cond( `iterationlimit',"`iterationlimit'",    "50")
	loc   final          =cond("`final'"       == "",        "True", "False")
	loc   alpha          =cond("`alpha'"       != "",  "`alpha'",     "None")
	loc   solver         =cond("`solver'"      != "", "'`solver''",   "None")
	if `"`cvxopt'"'      != ""												///
	loc   cvxopt         =", " + ustrregexrf(`"`cvxopt'"',  "^\s*,",      "")
	cap python: dict(**{}  `cvxopt')			   /* keyword arguments only */
	if _rc                                                                    {
		di as err "cvxopt() must contain Python keyword arguments, e.g. "	///
				  "max_iter=1000"
		exit 198
	}
	loc   condtolerance  =cond( `condtolerance'<.,"`condtolerance'",  "None")
	// estimate with pytmpinv: warnings are displayed as notes, an error
	// exits with r(7102)
	if ("`b_array1'" == "None"  |        "`b_array2'" == "None")              {
		di as err "RHS error: brow() and bcol() are misspecified"
		error 7102
	}
	python: `TMPinv', `warnings', `error' = _(None, False,                  ///
	                                           fun=tmpinv,                  ///
	                                      **dict(S=`S_array',               ///
	                                             M=`M_array',               ///
	                                         b_row=`b_array1',              ///
	                                         b_col=`b_array2',              ///
	                                         b_val=`b_array3',              ///
	                                             i=`i',                     ///
	                                             j=`j',                     ///
	                                 zero_diagonal=`zerodiagonal',          ///
	                                       reduced=`rm_list',               ///
	                                     symmetric=`symmetric',             ///
	                                        bounds=_b(`lowerbound',         ///
	                                                  `upperbound'),        ///
	                                 replace_value=`replacevalue',          ///
	                                    slack_sign=`slacksign',             ///
	                                         scale=`scale',                 ///
	                                   sweep_limit=`sweeplimit',            ///
	                                             r=`r',                     ///
	                                             Z=`Z_array',               ///
	                                         rcond=`rcond',                 ///
	                                     tolerance=`tolerance',             ///
	                               iteration_limit=`iterationlimit',        ///
	                                         final=`final',                 ///
	                                         alpha=`alpha',                 ///
	                                        solver=`solver',                ///
	                                cond_tolerance=`condtolerance'          ///
	                                                              `cvxopt'))
	python:           `warnings' = [SFIToolkit.displayln('{txt}note: '+k  ) ///
	                                for k in dict.fromkeys(str(w.message  ) ///
	                                for w in `warnings'                   )]
	python:                         Macro.setLocal("`error'", `error'     )
	if "``error''"  != ""                                                     {
		di as err   "``error''"
		exit 7102
	}
	python:  del      `warnings', `error'
	mata:    st_eclear()                               // store results
	eret post,         esample(`touse')
	qui  count   if    e(sample)
	eret sca N      =  r(N)
	loc      code      "`TMPinv'.full"
	_store   full,     py(`code', True ) r(e) t(macro )
	loc      code      "1 if `TMPinv'.full else len(`TMPinv'.model)"
	_store   model_n,  py(`code', True ) r(e) t(macro )
	loc      code      "'.' if `TMPinv'.sweeps is None else `TMPinv'.sweeps"
	_store   sweeps,   py(`code', True ) r(e) t(macro )
	loc      code      "None if `TMPinv'.converged is None else "
	loc      code      "`code'float(`TMPinv'.converged)"
	_store   converged, py(`code'      ) r(e) t(scalar)
	foreach  s   in    change residual                                        {
		loc  code      "None if `TMPinv'.check is None else "
		loc  code      "`code'`TMPinv'.check['`s'']"
		_store check_`s', py(`code'    ) r(e) t(scalar)
	}
	loc      code      "`TMPinv'.x"
	_store   X,        py(`code'       ) r(e) t(matrix)
	loc      code      "`TMPinv'.replaced.astype(float64)"
	_store   replaced, py(`code'       ) r(e) t(matrix)
	python:  Macro.setGlobal("e(tmpinv)",          _dump(`TMPinv'.model))
	python:  del      `TMPinv'
	eret loc cmdline   tmpinv  `0'
	eret loc cmd       tmpinv
	eret loc estat_cmd tmpinv estat
	eret loc title     TMPinv estimation
	_update `reduced'								   // load the (block) fit
	_summary										   // print summary
end

program define _estat, eclass
	version 16.0
	tempname tmp warnings error cv
	// require a result of tmpinv in e()
	cap conf mat e(X)
	if _rc {
		di as err "results of tmpinv not found"
		exit 301
	}
	// syntax
	syntax																	///
	[anything], [															///
		REDuced(int -1)														///
		RESET THRESHold(real 0) BAR HBAR MATrix(name) NCOLs(int 1)			///
		SAMPLEsize(int 50) SEED(int -1) DISTribution(string) PARTial		///
		SIMulate Level(cilevel) ALPHAS(numlist >=0 <=1) FOLDS(int 5)		///
	]
	// check the options and convert them to arguments of the CLSP methods
	if ("`anything'"                                         == "")           {
		di as err "subcommand required"
		exit 321
	}
	if (`threshold'                          <  0)                            {
		di as err "threshold() must be non-negative"
		exit 198
	}
	if ("`bar'"               != "" & "`hbar'"               != "")           {
		di as err "must specify either bar or hbar option"
		exit 198
	}
	loc   reset          =cond("`reset'"       != "",        "True", "False")
	loc   matrix         =cond("`matrix'"      != "",    "`matrix'","rmsa_i")
	loc   seed           =cond( `seed'         >=  0,      "`seed'",  "None")
	loc   distribution   =cond("`distribution'"!= "",                       ///
												  "'`distribution''", "None")
	loc   partial        =cond("`partial'"     != "",        "True", "False")
	loc   simulate       =cond("`simulate'"    != "",        "True", "False")
	loc   alphas         =cond("`alphas'"      != "",                       ///
						  "[" + ustrregexra(ustrtrim("`alphas'"),			///
											"\s+", ", ") + "]",				///
											"(0, 0.25, 0.5, 0.75, 1)")
	// row-deletion correlogram of the constraint rows (CLSP.corr())
	if  ustrregexm( `"`anything'"',                "^corr",      1)           {
		_update  `reduced'							   // load the (block) fit
		python:  `tmp', `warnings', `error' = _(None, False,                ///
		                                         fun=`s(clsp)'.corr,        ///
		                                **dict(reset=`reset',               ///
		                                   threshold=`threshold'          ))
		python:         `warnings' = [SFIToolkit.displayln('{txt}note: '+k) ///
		                              for k in dict.fromkeys(str(w.message) ///
		                              for w in `warnings'                 )]
		python:                       Macro.setLocal("`error'", `error'   )
		if "``error''"  != ""												  {
			di as err      "``error''"
			exit 7102
		}
		_storeall `s(clsp)'							   // store results
		python:  Macro.setGlobal("e(tmpinv)",        _dump(`s(tmpinv)'))
		python:  del    `warnings', `error'
		_summary									   // display, store r()
		if "`bar'"      != ""  |											///
		   "`hbar'"     != ""                                                 {
			loc b        = cond("`bar'" != "",    "bar", "hbar")
			tempname f
			mkf     `f'
			frame   `f':   qui svmat    e(`matrix'), n(`matrix')
			frame   `f':   qui g constraint    = _n
			frame   `f':   if `: colsof e(`matrix')' < 2 ren `matrix'* `matrix'
			loc j    = 1							   // plot result
			frame   `f':   foreach var of varl               `matrix'*        {
				graph `b' `var', over(constraint) title("`var'")			///
								 name(_tmpinv`j', replace) nodraw
				loc  g "`g' _tmpinv`j'"
				loc  ++j
			}
			graph combine   `g', cols(`ncols'   )							///
								 name(`matrix', replace) nodraw
			graph drop      `g'
			graph display   `matrix'
		}
		exit 0
	}
	// bootstrap or Monte Carlo t-test of the NRMSE (CLSP.ttest())
	if  ustrregexm( `"`anything'"',                "^ttest",     1)           {
		_update  `reduced'							   // load the (block) fit
		python:  `tmp', `warnings', `error' = _(None, False,                ///
		                                         fun=`s(clsp)'.ttest,       ///
		                                **dict(reset=`reset',               ///
		                                 sample_size=`samplesize',          ///
		                                        seed=`seed',                ///
		                                distribution=`distribution',        ///
		                                     partial=`partial',             ///
		                                    simulate=`simulate'           ))
		python:         `warnings' = [SFIToolkit.displayln('{txt}note: '+k) ///
		                              for k in dict.fromkeys(str(w.message) ///
		                              for w in `warnings'                 )]
		python:                       Macro.setLocal("`error'", `error'   )
		if "``error''"  != ""												  {
			di as err      "``error''"
			exit 7102
		}
		_storeall `s(clsp)'							   // store results
		python:  Macro.setGlobal("e(tmpinv)",        _dump(`s(tmpinv)'))
		if "`distribution'"          != "None"								///
		mata: st_global("e(distribution)", subinstr("`distribution'","'","",.))
		tempname f
		mkf     `f'
		frame   `f':   qui svmat    e(nrmse_ttest), n(nrmse_ttest)
		frame   `f':   ren            nrmse_ttest*    nrmse_ttest
		frame   `f':   qui sum
		loc t   `r(N)' `r(mean)' `r(sd)'									///
				`=cond("`partial'" == "True",e(nrmse_partial),e(nrmse))'
		python:  del    `warnings', `error'
		_summary									   // display, store r()
		if `: word 1 of `t'' > 1 & real("`: word 4 of `t''") < .			///
		ttesti  `t', l(`level')						   // print ttest
		exit 0
	}
	// choice of alpha by K-fold cross-validation over the model rows
	// (CLSP.cv_alpha())
	if  ustrregexm( `"`anything'"',                "^cv",        1)           {
		_update  `reduced'							   // load the (block) fit
		python:  `tmp', `warnings', `error' = _(None, False,                ///
		                                         fun=`s(clsp)'.cv_alpha,    ///
		                                **dict(alphas=`alphas',             ///
		                                        folds=`folds',              ///
		                                         seed=`seed',               ///
		                                        refit=False               ))
		python:         `warnings' = [SFIToolkit.displayln('{txt}note: '+k) ///
		                              for k in dict.fromkeys(str(w.message) ///
		                              for w in `warnings'                 )]
		python:                       Macro.setLocal("`error'", `error'   )
		if "``error''"  != ""												  {
			di as err      "``error''"
			exit 7102
		}
		_storeall `s(clsp)'							   // store results
		python:  Macro.setGlobal("e(tmpinv)",        _dump(`s(tmpinv)'))
		python:  Matrix.store("`cv'",                _cv(`tmp'              ))
		python:  Macro.setLocal("best",        str(`tmp'['best'       ]))
		python:  Macro.setLocal("informative", str(`tmp'['informative']))
		python:  Macro.setLocal("reason",      str(`tmp'['reason'     ]))
		python:  del   `tmp', `warnings', `error'
		qui _summary								   // store r()
		mat colnames `cv' = alpha cv_rmse_mean cv_rmse_sd valid
		di as res _n "Cross-validation of alpha (`folds' folds):"
		matlist  `cv', names(columns) format(%12.0g) lines(oneline)
		di as txt "  best alpha: "   as res "`best'"						///
		   as txt "   informative: " as res "`informative'"
		if "`reason'"   != "None"											///
		di as txt "  reason: "       as res "`reason'"
		mata:    st_rclear()                           // store results
		mata:    st_matrix("r(cv)",          st_matrix("`cv'"             ))
		mata:    st_matrixcolstripe("r(cv)", st_matrixcolstripe("`cv'"    ))
		mata:    st_numscalar("r(best)",           strtoreal("`best'"     ))
		mata:    st_global("r(informative)",                 "`informative'")
		if "`reason'"   != "None"											///
		mata:    st_global("r(reason)",                    `"`reason'"'    )
		exit 0
	}
	di as err "{bf:estat `anything'} not valid"
	exit 321
end

program define _update, eclass
	version 16.0
	args reduced
	tempname tmp
	// the fitted (block) models from e(tmpinv); the block e(model_i), or
	// the block reduced (a negative position counts from the last), into
	// e()
	cap python:              `tmp' = _load(Macro.getGlobal("e(tmpinv)"   ))
	if _rc {
		di as err "results of tmpinv not found"
		exit 301
	}
	python:                          Macro.setGlobal("s(tmpinv)", "`tmp'" )
	if ("`reduced'" != "" & "`reduced'" != "`e(model_i)'" )                   {
		if               abs(`reduced') >   `e(model_n)'  {
			di as err  "list index out of range"
			exit 7102
		}
		mata:  st_global("e(model_i)",   strofreal(  `reduced' < 0    ?     ///
			                            `e(model_n)'+`reduced' + 1    :     ///
			                                         `reduced'           ))
	}
	mata:      st_global("s(clsp)",    "`s(tmpinv)'[`e(model_i)'-1]"      )
	_storeall `s(clsp)'								   // store results
end

program define _storeall, eclass
	version 16.0
	args CLSP
	// scalars, macros and matrices of the fitted (block) model in e()
	foreach  s   in    iteration_limit r r_max rcond tolerance alpha rank	///
					   rho residual kappaC kappaB kappaA rmsa rmsa_failures	///
					   r2_partial nrmse nrmse_partial nrmse_ttest_failures	///
					   slack_sign scale                                       {
		loc  code             "`CLSP'.`s'"
		_store  `s',   py(`code'       ) r(e) t(scalar)
	}
	foreach  s   in    tol_v kkt_error bound_error eq_error                   {
		loc  code             "`CLSP'.status.get('`s'')"
		_store  `s',   py(`code'       ) r(e) t(scalar)
	}
	loc  code "int(`CLSP'.fixed.sum()) if `CLSP'.fixed is not None else 0"
	_store   n_fixed,  py(`code'       ) r(e) t(scalar)
	foreach  s   in    final seed distribution                                {
		loc  code   =  cond(! inlist("`s'", "distribution"      ),			///
							  "`CLSP'.`s'",									///
							  "`CLSP'.`s'.__code__.co_names[-1]")
		_store  `s',   py(`code', True ) r(e) t(macro )
	}
	foreach  s   in    step1 rho final solver retry polish                    {
		loc  name   =  cond("`s'" == "rho",   "rho_source",					///
					   cond("`s'" == "final", "final_status", "`s'"))
		loc  code             "`CLSP'.status.get('`s'')"
		_store  `name', py(`code', True ) r(e) t(macro )
	}
	foreach  s   in    A C_idx b Z zhat0 zhat z x y sv_discarded x_lb x_ub	///
					   rmsa_i rmsa_dkappaC rmsa_dkappaB rmsa_dkappaA		///
					   rmsa_dnrmse rmsa_dzhat rmsa_dz rmsa_dx nrmse_ttest	///
					   z_lower z_upper x_lower x_upper y_lower y_upper        {
		loc  code             "_f(`CLSP'.`s')"
		_store  `s',   py(`code'       ) r(e) t(matrix)
	}
end

program define _reorder, eclass
	version 16.0
	loc rows =  e(C_idx)[1, 1]
	loc cols =  e(C_idx)[1, 2]
	// e(): hide the internal results, label the rows and columns of the
	// matrices (C/S/M blocks)
	foreach  s   in    N iteration_limit r r_max rcond tolerance alpha rank	///
					   rho residual kappaC kappaB kappaA rmsa rmsa_failures	///
					   r2_partial nrmse nrmse_partial nrmse_ttest_failures	///
					   slack_sign scale n_fixed tol_v kkt_error bound_error	///
					   eq_error converged check_change check_residual         {
		cap mata:      st_numscalar("e(`s')",      st_numscalar("e(`s')"),  ///
									anyof(("iteration_limit", "r_max",		///
										   "tol_v", "rmsa_failures",		///
										   "nrmse_ttest_failures"), "`s'")	///
									?      "hidden" :"visible"          )
	}
	foreach  s   in    distribution seed final step1 rho_source             ///
					   final_status solver retry polish sweeps model_n		///
					   model_i full tmpinv title estat_cmd cmd cmdline        {
		cap mata:         st_global("e(`s')",         st_global("e(`s')"),  ///
									anyof(("full", "tmpinv"),    "`s'" )    ///
									?      "hidden" :"visible"          )
	}
	foreach  s   in    y_upper y_lower x_upper x_lower z_upper z_lower		///
					   nrmse_ttest rmsa_dx rmsa_dz rmsa_dzhat rmsa_dnrmse	///
					   rmsa_dkappaA rmsa_dkappaB rmsa_dkappaC rmsa_i x_ub	///
					   x_lb sv_discarded y x z zhat zhat0 replaced X Z rhs	///
					   C_idx A                                                {
		cap conf mat e(`s')
		if      _rc                   continue
		mata:             st_matrix("e(`s')",         st_matrix("e(`s')"),  ///
									anyof(("Z","rhs","C_idx","A",			///
										   "sv_discarded"),"`s'") |			///
									ustrregexm("`s'","(rmsa|ttest)",   1)   ///
									?      "hidden" :"visible"          )
		loc     x     ""
		if      inlist(  "`s'",            "x","x_lower","x_upper"      )	///
		loc     x     =   cond(colsof(e(`s')) == 1, `","`s'""', "skip")
		if               "`x'" == "skip"  continue /* skip if non-vector     */
		if      inlist(  "`s'", "sv_discarded", "x_lb", "x_ub", "X",		///
								"replaced"                              )	///
		continue
		if      matmissing(e(`s')) & rowsof(e(`s')) * colsof(e(`s')) == 1	///
		continue                                   /* skip if empty          */
		mata:   tmp =           st_matrixrowstripe("e(`s')"             )
			 if inlist(  "`s'", "A","rhs"                               )	///
		mata:   tmp[.,          1] =             J( rows(tmp),    1, "M");  ///
			    if (`rows') tmp[1..`rows', 1] =  J(`rows',        1, "C");;
		else if inlist(  "`s'", "C_idx"                                 )	///
		mata:   tmp =                             ("",               "C");
		else if inlist(  "`s'", "Z","zhat","zhat0","z","z_lower",           ///
								"z_upper"                            `x')	///
		mata:   tmp[.,          1] =             J( rows(tmp),    1, "S");  ///
			    if (`cols') tmp[1..`cols', 1] =  J(`cols',        1, "C");;
		else if inlist(  "`s'", "y","y_lower","y_upper"                 )	///
		mata:   tmp[.,          1] =             J( rows(tmp),    1, "S");
		mata:                   st_matrixrowstripe("e(`s')",                ///
			                    /* row    stripes     */ tmp            )
		mata:   tmp =           st_matrixcolstripe("e(`s')"             )
			 if inlist(  "`s'", "A","Z"                                 )	///
		mata:   tmp[.,          1] =             J( rows(tmp),    1, "S");  ///
			    if (`cols') tmp[1..`cols', 1] =  J(`cols',        1, "C");;
		else if inlist(  "`s'", "C_idx"                                 )	///
		mata:   tmp =                             ("","rows")\("","cols");
		else																///
		mata:   tmp =                             ("",             "`s'");
		mata:                   st_matrixcolstripe("e(`s')",                ///
			                    /* column stripes     */ tmp            )
	}
	// r(): the summary macros and the min, max, mean and sd of the bands
	// and of the correlogram
	foreach  s   in    inverse x_bounds                                       {
		mata:             st_global("r(`s')",         st_global("r(`s')"))
	}
	foreach  s   in    y_upper y_lower x_upper x_lower z_upper z_lower		///
					   rmsa_dx rmsa_dz rmsa_dzhat rmsa_dnrmse rmsa_dkappaA	///
					   rmsa_dkappaB rmsa_dkappaC rmsa_i                       {
		mata:             st_matrix("r(`s')",         st_matrix("r(`s')"))
		cap conf mat r(`s')
		if _rc   continue
		if colsof(r(`s')) != 4 {                 /* drop if empty            */
			mata:         st_matrix("r(`s')",                       J(0,0,.))
			continue
		}
		mata:                   st_matrixrowstripe("r(`s')",  ("","`s'" ))
		mata:                   st_matrixcolstripe("r(`s')",                ///
			                                      ("","min" )\("","max" )\  ///
			                                      ("","mean")\("","sd"  ))
	}
end

program define _store, eclass
	version 16.0
	tempname tmp
	// syntax
	syntax name, PYthon(string asis) Result(string) Type(string)
	loc result =             substr(strlower("`result'"),             1, 1)
	loc type   =          strproper(strlower("`type'"                    ))
	// store a Python value as a scalar, macro or matrix in e() or r()
	mata:     st_local("_type",    ("scalar",      "local",   "matrix"   )[ ///
		               selectindex(("Scalar",      "Macro",   "Matrix"   )  ///
		                           :==                          "`type'")])
	mata:     st_local("_attr",    ("setValue",    "setLocal", "store"   )[ ///
		               selectindex(("Scalar",      "Macro",   "Matrix"   )  ///
		                           :== "`type'"                         )])
	mata:     st_local("_fun",     ("numscalar",   "global",  "matrix"   )[ ///
		               selectindex(("Scalar",      "Macro",   "Matrix"   )  ///
		                           :==                          "`type'")])
	if       "`namelist'" == "rcond"										///
	cap python:      Macro.setLocal("python",  str(-1 if         `python'   ///
		                                           is True  else `python'))
	cap python:      `type'.`_attr'('`tmp'',                  _( `python'))
	if _rc																	///
	mata:    st_`_fun'(   "`result'(`namelist')",  .                      )
	if       "`namelist'" == "b"                   loc namelist  "rhs"
	if       "`namelist'" == "C_idx"  |										///
			 "`result'"   == "r"											///
	mata:    st_matrix(   "`tmp'",                    st_matrix("`tmp'" )')
	mata:    st_`_fun'(   "`result'(`namelist')",                           ///
		     st_`=cond(   "`_fun'"!="global","`_fun'","local")'("`tmp'" ) )
end

program define _summary, sclass
	version 16.0
	tempname tmp warnings error
	python:  `tmp', `warnings', `error' = _(None, False,                    ///
	                                         fun=`s(clsp)'.summary,         ///
	                              **dict(display=False                    ))
	python:         `warnings' = [SFIToolkit.displayln('{txt}note: '+k)     ///
		                          for k in dict.fromkeys(str(w.message)     ///
		                          for w in `warnings'                     )]
	python:                       Macro.setLocal("`error'", `error'       )
	if "``error''"  != ""                                                     {
		di as err      "``error''"
		exit 7102
	}
	mata:    st_rclear()                               // store results
	foreach  s   in    inverse x_bounds                                       {
		loc  code      "`tmp'['`s'']"
		cap _store `s', py(`code', True ) r(r) t(macro )
	}
	foreach  s   in    rmsa_i rmsa_dkappaC rmsa_dkappaB rmsa_dkappaA		///
					   rmsa_dnrmse rmsa_dzhat rmsa_dz rmsa_dx				///
					   z_lower z_upper x_lower x_upper y_lower y_upper        {
		loc  code      "_f(`tmp'['`s''])"
		cap _store `s', py(`code'       ) r(r) t(matrix)
	}
	foreach  v   in           `s(tmpinv)' `tmp' `warnings' `error'            {
		cap  python:    del   `v'
	}
	cap sret loc tmpinv  ""
	cap sret loc clsp    ""
	_reorder
	if ("`e(full)'" != "True")												///
	di as  res  _n                                               "Reduced "	///
	   ustrregexrf(strproper("`e(title)'"), "tm\w+", "TMPinv", 1) " Model:"	///
	   as  txt  _n  %-20s                                     "  Position:"	///
	   as  res      %18s                    " `e(model_i)' of `e(model_n)'"	///
	   as  txt  _n  %-20s                                     "  Sweeps:"	///
	   as  res      %18s                                       " `e(sweeps)'"
	cap conf sca e(converged)						   // sweeps settled
	if ("`e(full)'" != "True" & ! _rc)                                        {
		mata:  display(_sprint("Converged",   ("False","True")[             ///
			                               st_numscalar("e(converged)" ) + 1]))
		mata:  display(_sprint("Check (change)",                           ///
			                                st_numscalar("e(check_change)"  )))
		mata:  display(_sprint("Check (residual)",                         ///
			                                st_numscalar("e(check_residual)")))
	}
	loc p  "partial"
	di as  res  _n "Estimator Configuration:"		   // print results
	mata:  display(_sprint("Generalized inverse",  st_global("r(inverse)"  )))
	mata:  display(_sprint("Iterations (r)",  _int(st_numscalar("e(r)"     ))))
	mata:  display(_sprint("Tolerance",         st_numscalar("e(tolerance)")))
	mata:  display(_sprint("Final correction",     st_global("e(final)"    )))
	mata:  display(                                usubinstr(               ///
				  _sprint("Regularization (a)", st_numscalar("e(alpha)")),  ///
				  "(a)",  "(α)",  .                                         ))
	if "`e(retry)'" != "" & "`e(retry)'" != "None"							///
	mata:  display(_sprint("Step 2 retry",         st_global("e(retry)"    )))
	mata:  display(_sprint("Bounds (x)",           st_global("r(x_bounds)" )))
	mata:  display(_sprint("Slack sign (S ≥ 0)",  ("False","True")[         ///
		                                   st_numscalar("e(slack_sign)") + 1]))
	mata:  display(_sprint("Column scaling",      ("False","True")[         ///
		                                   st_numscalar("e(scale)"     ) + 1]))
	mata:  display(_sprint("Fixed variables", _int(st_numscalar("e(n_fixed)"))))
	di as  res  _n "Numerical Stability:"
	mata:  display(_sprint("kappaC",            st_numscalar("e(kappaC)"   )))
	mata:  display(_sprint("kappaB",            st_numscalar("e(kappaB)"   )))
	mata:  display(_sprint("kappaA",            st_numscalar("e(kappaA)"   )))
	mata:  display(_sprint("rank",            _int(st_numscalar("e(rank)"  ))))
	cap conf sca e(rmsa)
	loc corr = ! _rc
	if `corr' loc corr = e(rmsa) < .
	if `corr'																///
	mata:  display(_sprint("rmsa",              st_numscalar("e(rmsa)"     )))
	if `corr'																///
	foreach s in   rmsa_i rmsa_dkappaC rmsa_dkappaB rmsa_dkappaA			///
				   rmsa_dnrmse rmsa_dzhat rmsa_dz rmsa_dx                     {
		mata: display(_sprint(usubstr("`s'", 6, .), st_matrix("r(`s')"     )))
	}
	di as  res  _n "Goodness of Fit:"
	mata:  display(_sprint("r2_`p'",            st_numscalar("e(r2_`p')"   )))
	mata:  display(_sprint("nrmse",             st_numscalar("e(nrmse)"    )))
	mata:  display(_sprint("nrmse_`p'",         st_numscalar("e(nrmse_`p')")))
	cap conf mat r(z_lower)
	if ! _rc																///
	foreach s in   z_lower z_upper x_lower x_upper y_lower y_upper            {
		mata: display(_sprint("`s'",               st_matrix("r(`s')"      )))
	}
end

* Mata code ***************
version 16.0

loc RS           real scalar
loc SS           string scalar
loc TR           transmorphic rowvector

mata:
mata set matastrict on

`SS' _sprint(`SS' l,    `TR' v)
{
    `SS'  t
    t     = l + ":"                                     /* pad by characters */
    if (orgtype(v) == "scalar")
    return("  {txt}" + t + max((0, 20 - ustrlen(t))) * " "                    +
             "{res}" + sprintf( "%16s", _format(v,    10)))
    else
    return("  {txt}" + t + max((0, 16 - ustrlen(t))) * " " +  "min="          +
             "{res}" + sprintf( "%10s", _format(v[1], 10))                    +
           "  {txt}"                             +  "max="                    +
             "{res}" + sprintf( "%10s", _format(v[2], 10))                    +
           "  {txt}"                             + "mean="                    +
             "{res}" + sprintf( "%10s", _format(v[3], 10))                    +
           "  {txt}"                             +   "sd="                    +
             "{res}" + sprintf( "%10s", _format(v[4], 10)))
}
`SS' _int(`RS' x)
{
    return(x < . ? strofreal(x, "%21.0f") : ".")    /* counts as integers    */
}
`SS' _format(`TR' x, |  `RS' w)
{
    `RS'  dp, ep
    `SS'  fixed
    w     = w != . ? w : 10
    dp    = max((3, trunc(w / 2) - 1))
    ep    = max((2, dp           - 1))

    if (isstring(x)) return(sprintf("%"+strofreal(w)+"s",                   x))
    fixed =                 sprintf("%"+strofreal(w)+"."+strofreal(dp)+"f", x)
    if ( missing(x)) return(sprintf("%"+strofreal(w)+"."+strofreal(dp)+"f", .))
    if ( !  (abs(x)  >= 10^(-(dp + 1))      & abs(x)    <  10^(w - dp)      &
          strlen(fixed)    <=      w))
                     return(sprintf("%"+strofreal(w)+"."+strofreal(ep)+"e", x))
    else             return(fixed)
}
end

* Python 3 code ***********
version 16.0
python:
# Stata Function Interface
from sfi import  Data, Macro, Matrix, Scalar, SFIToolkit
# Python Modules
from   warnings  import catch_warnings, simplefilter
from   itertools import zip_longest
from   pickle    import dumps,   loads, HIGHEST_PROTOCOL
from   base64    import b64encode,      b64decode
from   bz2       import compress,       decompress
try:
    from   numpy  import nan, array, ndarray, float64, random, isfinite, where
    from   clsp   import CLSP
    import clsp   as _clsp
    import tmpinv as _tmpinv
    from   tmpinv import tmpinv
    from   re     import findall                       # (major, minor) ≥ 5.1
    if  any(tuple(int(v) for v in findall(r'\d+', m.__version__)[:2]) < (5, 1)
            for m in (_tmpinv, _clsp)):
        raise ImportError
except:
    SFIToolkit.errprint('pytmpinv 5.1.0 or later (with pyclsp 5.1.0 or later) '
                        'not found; install from PyPI')
    SFIToolkit.error(7102)

def _(x, flag=False, fun=None, **kwargs):              # x for Stata, or fun()
                                                       # with warnings caught
    if  fun is None:
        return  (str(x)           if flag                         else
                 float('nan')     if x is None  or (isinstance(x, ndarray)
                                                and x.size  == 0) else
                 x.reshape(-1, 1) if               (isinstance(x, ndarray)
                                                and x.ndim  == 1) else
                 array([a.ravel() for  a in x],             dtype=float64)
                                  if                isinstance(x, list   )
                                  and           all(isinstance(a, ndarray)
                                  for  a in x)                    else
                 list(x.values()) if                isinstance(x, dict   )
                                                                  else  x)
    else:
        result, warnings, error = None, [], ''
        with catch_warnings(record=True) as warnings:
            simplefilter('always')
            try:
                result = fun(**kwargs)
            except Exception as e:
                error  = str(   e)
        return  result, warnings, error

def _b(l, u):                                          # (lo, hi) pairs
    f      = lambda v: None if v is None or v != v else float(v)
    n      = max(len(l), len(u))                       # a single value
    l      = l * n if len(l) == 1 else l               # applies to all
    u      = u * n if len(u) == 1 else u               # cells
    bounds = [(f(a), f(b)) for a, b in zip_longest(l, u, fillvalue=None)]
    if  bounds == [(None, None)]:
        return None
    return bounds[0] if len(bounds) == 1 else bounds

def _f(x):                                             # ±inf, nan: missing
    if  isinstance(x, dict):
        x = list(x.values())
    if  x is None:
        return None
    x = array(x, dtype=float64)
    return where(isfinite(x), x, nan)

def _cv(d):                                            # cv_alpha() table
    return array([d['alpha'], d['cv_rmse_mean'], d['cv_rmse_sd'],
                  d['valid']], dtype=float64).T

def _dump(l):                                          # fitted states for e()
    l = l if isinstance(l, list) else [l]
    d = [{k: v for k, v in vars(m).items()
          if not (k in ('rng',) or k.startswith('_') or callable(v))}
         for m in l]
    return b64encode(compress(dumps(d, protocol=HIGHEST_PROTOCOL), 9)).decode()

def _load(s):                                          # ... and back
    result = []
    for d in loads(decompress(b64decode(s))):
        m  = CLSP()
        m.__dict__.update(d)
        m.rng = random.default_rng(m.seed)
        result.append(m)
    return result
end

program define _fullnumlist
	version 16.0
	/*
		numlist at full double precision: syntax checks the list as before,
		but its result keeps 13 significant digits, so each number is taken
		as typed, written with 18 significant digits (%25.17e: %25.17g
		dropped a digit, e.g. 1.2345678901234567e+19 became the next double)
		and kept as typed if that does not give the same double; a token
		that numlist expands (a range such as 0/5, or 1e400, a missing
		value) is expanded alone
	*/
	args lname list max
	if (`"`list'"' == "") exit
	loc 0 `", `lname'(`list')"'
	syntax , `lname'(numlist miss `=cond("`max'" != "", "max=`max'", "")')
	loc out
	foreach t of loc list {
		if      ustrregexm("`t'", "^\.[a-z]?$") loc out `out' `t'
		else if (real("`t'") < .)                                           {
			loc v  = strtrim(string(real("`t'"), "%25.17e"))
			if (real("`v'") != real("`t'")) loc v `t'
			loc out `out' `v'
		}
		else                                                                {
			cap numlist "`t'", miss
			if _rc                                                          {
				c_local `lname' ``lname''          // as numlist expands it
				exit
			}
			loc out `out' `r(numlist)'
		}
	}
	c_local `lname' `out'
end
