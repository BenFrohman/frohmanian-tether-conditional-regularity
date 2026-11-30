# Truth Gate

This repository locks the Lean-certified claims of three papers against
the official kernel certificate. There is no author-approval job, and
PENDING is not a failure. `draft_dirs` is empty: no Lean file is exempt
from the forbidden-token scan. File lists for every build scan come from
`git ls-files '*.lean'` (omitting only `.lake/`). Any `sorry` in the official
`lake build` log fails the check.

Scope: the main lock certifies Theorem A,
`BKMCriterionSmooth → (FormBPerSolution ↔ AnalyticBridgeStatement)`, together with
`∀ C⋆, ¬ HypothesisB C⋆` and `¬ BKMCriterion`. `BKMCriterionSmooth` is an assumption,
not a theorem of this development. Clay Millennium Problem Statement (B) remains open.

## Unified paper

- Path: `paper/Frohmanian_Tether_Unified.tex`
- SHA-256: `952eff8ad84bf7910ec13354b47732166b08e8ec722c43fb5b0a3558f79995e7`
- Main theorems: `ClassicalNS.analyticBridge_iff_formB`, `ClassicalNS.not_hypothesisB`, `ClassicalNS.not_BKMCriterion`
- Companion theorem (additional lock `unified-formB-Hs`): `ClassicalNS.formB_Hs_bound`

Verbatim locked quotes:

```
\begin{definition}[Hypothesis~B, Lean \texttt{HypothesisB}]\label{def:hypB}
For a bound \(C_\star:\R\to\R\), Hypothesis~B says: for every viscosity \(\nu\), every initial datum \(\uvec_0\), every maximal classical solution \(\mathrm{sol}\), and every \(T>0\),
\[
\texttt{gradIntegral}(\mathrm{sol},T)\le \texttt{ENNReal.ofReal}(C_\star(T)).
\]
\end{definition}
```

```
\begin{definition}[Lean \texttt{BKMCriterion}]\label{def:bkmAll}
\texttt{BKMCriterion} says: for every viscosity \(\nu\), every initial datum \(\uvec_0\), and every maximal classical solution with \(T^\star\neq\top\),
\[
\int_{[0,T^\star)}^\texttt{-}\texttt{ENNReal.ofReal}(\texttt{gradLinf}(\uvec(t)))\,dt=\top.
\]
\end{definition}
```

```
\begin{definition}[Named BKM hypothesis, Lean \texttt{BKMCriterionSmooth}]\label{def:bkm}
\texttt{BKMCriterionSmooth} says: for every viscosity \(\nu\), every smooth, periodic, divergence-free initial datum \(\uvec_0\), and every maximal classical solution with \(T^\star\neq\top\),
\[
\int_{[0,T^\star)}^\texttt{-}\texttt{ENNReal.ofReal}(\texttt{gradLinf}(\uvec(t)))\,dt=\top.
\]
This is a named hypothesis in the Lean development, written after the Beale--Kato--Majda continuation criterion~\cite{BKM1984}. It is not proved in Lean.
\end{definition}
```

```
\begin{definition}[Form~B per solution, Lean \texttt{FormBPerSolution}]\label{def:formB}
Form~B per solution says: for every \(\nu>0\), every smooth, periodic, divergence-free initial datum \(\uvec_0\), every maximal classical solution \(\mathrm{sol}\), and every \(T>0\), there is a real number \(C\) with
\[
\texttt{gradIntegral}(\mathrm{sol},T)\le \texttt{ENNReal.ofReal}(C).
\]
\end{definition}
```

```
\begin{definition}[Analytic bridge statement, Lean \texttt{AnalyticBridgeStatement}]\label{def:bridge}
The analytic bridge statement says: for every \(\nu>0\) and every smooth, periodic, divergence-free initial datum \(\uvec_0\), every maximal classical solution satisfies \(T^\star=\top\) and \(\texttt{gradIntegral}(\mathrm{sol},T)<\top\) for every \(T>0\).
\end{definition}
```

```
\begin{proposition}[Lean \texttt{not\_hypothesisB}, \texttt{not\_BKMCriterion}]\label{prop:false}
(i) For every bound \(C_\star:\R\to\R\) there are a viscosity \(\nu\), an initial datum \(\uvec_0\), a maximal classical solution \(\mathrm{sol}\) and a time \(T>0\) with \(\texttt{ENNReal.ofReal}(C_\star(T))<\texttt{gradIntegral}(\mathrm{sol},T)\). Hence Hypothesis~B fails for every \(C_\star\).
(ii) There are a viscosity \(\nu\), an initial datum \(\uvec_0\) and a maximal classical solution with \(T^\star\neq\top\) and \(\int_{[0,T^\star)}^\texttt{-}\texttt{ENNReal.ofReal}(\texttt{gradLinf}(\uvec(t)))\,dt\neq\top\). Hence \texttt{BKMCriterion} is false.
\end{proposition}
```

```
\begin{theorem}[Conditional equivalence, Lean \texttt{analyticBridge\_iff\_formB}]\label{thm:A}
If \texttt{BKMCriterionSmooth} holds, then Form~B per solution holds if and only if the analytic bridge statement holds.
\end{theorem}
```

```
A companion Lean theorem, \texttt{formB\_Hs\_bound}, gives a direct \(H^s\)-style bound under the additional named hypothesis \texttt{KatoPonceEnergy} (a cited Kato--Ponce energy inequality on genuine solutions, not proved in Lean): if Form~B per solution and \texttt{BKMCriterionSmooth} hold, then for every smooth, periodic, divergence-free initial datum \(\uvec_0\), every maximal classical solution and every \(T>0\) there is a real number \(C\) such that on \([0,T]\),
\[
\texttt{HsR}(s,\uvec(t))\le \texttt{HsR}(s,\uvec_0)\exp\bigl(C_s\max(C,0)\bigr).
\]
The content of that bound for a zero dummy norm is trivial (\texttt{kp\_trivial}); its intended content is for a true \(H^s\) norm, which Mathlib does not yet supply on \(\T^3\).
```

## Vacuity note

- Path: `paper/vacuity-audit/vacuity_audit.tex`
- SHA-256: `a30f0f15d65e4cf041b037a74f99eec3033b48984310c0126ee7bdf1f14fbf73`
- Additional lock `vacuity-audit`: every theorem and proposition the note states.

Verbatim locked quotes:

```
\begin{theorem}[\lean{analytic\_bridge\_target\_statement\_false}]
The legacy target statement is false.
\end{theorem}
```

```
\begin{theorem}[\lean{not\_nonempty\_BKMCriterion}]
For every $N$, the legacy type \lean{BKMCriterion N} is empty.
\end{theorem}
```

```
\begin{theorem}[\lean{hypothesisB\_holds}, \lean{clayStatementB\_holds}]
Every \lean{NavierStokesUnifiedData} satisfies Hypothesis~B and \lean{clayStatementB}.
\end{theorem}
```

```
\begin{proposition}[non-vacuity; all proved in Lean]\leavevmode
\begin{enumerate}
\item \lean{const\_isClassicalNS}, \lean{nonempty\_NSSolution\_zero}: for every
$c\in\R^3$, $u\equiv c$, $p\equiv 0$ is a classical solution with $\Tstar=\top$;
in particular \lean{NSSolution ν 0} is inhabited for $\nu>0$.
\item \lean{zero\_field\_is\_global}: a solution with zero data that vanishes on its
lifespan has $\Tstar=\top$. Hence \lean{old\_counterexample\_invalid}: there is no
\lean{NSSolution} with $u_0=0$, $u\equiv 0$ and $\Tstar=1$.
\item \lean{linear\_in\_time\_not\_NS}: for any $\Tstar>0$, $u(t,x)=t\,e_0$, $p\equiv 0$
is \emph{not} a classical solution. (At any $r\in(0,\Tstar)$ the time derivative of the
first component is $1$, while every spatial derivative of the $x$-independent field
vanishes, so the right-hand side is $0$; uniqueness of derivatives gives $1=0$.)
\end{enumerate}
\end{proposition}
```

```
\begin{lemma}[\lean{gradLinf\_continuousOn}]
If $0\le T$ and $T<\Tstar$, then $t\mapsto\|\nabla u(t)\|_\infty$ is continuous on
$[0,T]$.
\end{lemma}
```

```
\begin{theorem}[\lean{global\_implies\_gradIntegral\_finite}]
If $\Tstar=\top$ then $\int_{[0,T)}\|\nabla u(t)\|_\infty\,dt<\infty$ for every $T$.
\end{theorem}
```

```
\begin{definition}[\lean{BKMCriterion}]
For every maximal classical solution with $\Tstar\neq\top$:
$\int_{[0,\Tstar)}\|\nabla u(t)\|_\infty\,dt = \infty$.
\end{definition}
```

```
\begin{theorem}[\lean{not\_BKMCriterion}]
\lean{BKMCriterion} is false.
\end{theorem}
```

```
\begin{definition}[\lean{BKMCriterionSmooth}, cited]
For every smooth, periodic, divergence-free $u_0$ and every maximal classical solution
with $\Tstar\neq\top$: $\int_{[0,\Tstar)}\|\nabla u(t)\|_\infty\,dt = \infty$.
\end{definition}
```

```
\begin{theorem}[\lean{not\_hypothesisB}]
For every $C_\star$, Hypothesis~B (a uniform bound
$\int_{[0,T)\cap L}\|\nabla u\|_\infty\le C_\star(T)$ over all solutions and all $T>0$)
fails.
\end{theorem}
```

```
\begin{definition}[\lean{FormBPerSolution}]
For every $\nu>0$, every smooth, periodic, divergence-free $u_0$, every maximal classical
solution and every $T>0$ there is a real $C$ with
$\int_{[0,T)\cap L}\|\nabla u\|_\infty\le C$.
\end{definition}
```

```
\begin{theorem}[conditional; proved in Lean]\leavevmode
\begin{enumerate}
\item \lean{gradIntegral\_finite\_implies\_global}: \lean{BKMCriterionSmooth}, a smooth,
periodic, divergence-free $u_0$ and finiteness of
$\int_{[0,T)\cap L}\|\nabla u\|_\infty$ for all $T>0$ imply $\Tstar=\top$.
\item \lean{clayB\_iff\_gradIntegral\_finite}: under \lean{BKMCriterionSmooth}, for a
smooth, periodic, divergence-free $u_0$, $\Tstar=\top$ iff those integrals are finite
for all $T>0$.
\item \lean{formB\_implies\_clayB}, \lean{analyticBridge\_of\_formB}: Form~B per solution
and \lean{BKMCriterionSmooth} imply that every maximal solution with smooth, periodic,
divergence-free data is global.
\item \lean{formB\_Hs\_bound}: adding the cited Kato--Ponce inequality
$\|u(t)\|_{H^s}\le\|u_0\|_{H^s}+\int_0^t C_s\|\nabla u\|_\infty\|u\|_{H^s}$
gives, for smooth, periodic, divergence-free $u_0$ and every $T>0$, a real $C$ with
$\|u(t)\|_{H^s}\le\|u_0\|_{H^s}\exp(C_s\max(C,0))$ on $[0,T]$.
\end{enumerate}
\end{theorem}
```

```
\begin{proposition}[\lean{blowupModel}; proved]
$\Tstar=1$, $\|\omega\|_\infty(t)=\|S\|_\infty(t)=(1-t)^{-1}$ satisfies every field, and
\lean{clayStatementB} fails. Hence \lean{clayStatementB\_not\_automatic},
\lean{hypothesisB\_not\_automatic} and \lean{old\_trivialization\_fails}.
\end{proposition}
```

## Three Pillars note

- Path: `paper/Three_Pillars_NS.tex`
- SHA-256: `e98a58c50ee3d13ade6045535e13121afb23136cdedda616981c03efc2b5c83e`
- Additional lock `three-pillars`: `ClassicalNS.analyticBridge_iff_formB`

Verbatim locked quote:

```
\begin{theorem}[Conditional equivalence]\label{thm:conditional}
Suppose Lean's \texttt{BKMCriterionSmooth} holds: for every viscosity \(\nu\) and every smooth, periodic, divergence-free initial datum, every maximal classical solution (an object of type \texttt{NSSolution}) with \(T^\star\neq\top\) has \(\int_{[0,T^\star)}^\texttt{-}\texttt{ENNReal.ofReal}(\texttt{gradLinf}(\mathbf{u}(t)))\,dt=\top\). Then the following are equivalent: (a) for every viscosity \(\nu>0\), every smooth, periodic, divergence-free initial datum, every maximal classical solution and every \(T>0\), there is a real number \(C\) with \(\texttt{gradIntegral}(\mathrm{sol},T)\le\texttt{ENNReal.ofReal}(C)\); (b) for every viscosity \(\nu>0\) and every smooth, periodic, divergence-free initial datum, every maximal classical solution is global (\(T^\star=\top\)) and has \(\texttt{gradIntegral}(\mathrm{sol},T)<\top\) for every \(T>0\).
\end{theorem}
```
