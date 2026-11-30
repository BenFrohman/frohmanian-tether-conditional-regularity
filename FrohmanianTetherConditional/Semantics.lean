/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import FrohmanianTetherConditional.HypothesisBRefutation

/-!
# Truth Gate: semantics lock (see `TRUTH_GATE.md`)

PAPER_PATH: paper/Frohmanian_Tether_Unified.tex
PAPER_SHA256: b6052bfd1ca58b03252566f8e877309464330dcd595abb98ce74765b794f1d6f
PAPER_SECTION: Section 2 "The Lean hypotheses and the certified implication", Definitions def:hypB, def:bkmAll, def:bkm, def:formB, def:bridge, Proposition prop:false and Theorem thm:A

Locked paper claims: Theorem `thm:A` ("Conditional equivalence") and Proposition `prop:false`,
together with the definitions from which the hypotheses and conclusions are independently
transcribed.

PAPER_QUOTE_BEGIN
\begin{definition}[Hypothesis~B, Lean \texttt{HypothesisB}]\label{def:hypB}
For a bound \(C_\star:\R\to\R\), Hypothesis~B says: for every viscosity \(\nu\), every initial datum \(\uvec_0\), every maximal classical solution \(\mathrm{sol}\), and every \(T>0\),
\[
\texttt{gradIntegral}(\mathrm{sol},T)\le \texttt{ENNReal.ofReal}(C_\star(T)).
\]
\end{definition}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{definition}[Lean \texttt{BKMCriterion}]\label{def:bkmAll}
\texttt{BKMCriterion} says: for every viscosity \(\nu\), every initial datum \(\uvec_0\), and every maximal classical solution with \(T^\star\neq\top\),
\[
\int_{[0,T^\star)}^\texttt{-}\texttt{ENNReal.ofReal}(\texttt{gradLinf}(\uvec(t)))\,dt=\top.
\]
\end{definition}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{definition}[Named BKM hypothesis, Lean \texttt{BKMCriterionSmooth}]\label{def:bkm}
\texttt{BKMCriterionSmooth} says: for every viscosity \(\nu\), every smooth, periodic, divergence-free initial datum \(\uvec_0\), and every maximal classical solution with \(T^\star\neq\top\),
\[
\int_{[0,T^\star)}^\texttt{-}\texttt{ENNReal.ofReal}(\texttt{gradLinf}(\uvec(t)))\,dt=\top.
\]
This is a named hypothesis in the Lean development, written after the Beale--Kato--Majda continuation criterion~\cite{BKM1984}. It is not proved in Lean.
\end{definition}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{definition}[Form~B per solution, Lean \texttt{FormBPerSolution}]\label{def:formB}
Form~B per solution says: for every \(\nu>0\), every smooth, periodic, divergence-free initial datum \(\uvec_0\), every maximal classical solution \(\mathrm{sol}\), and every \(T>0\), there is a real number \(C\) with
\[
\texttt{gradIntegral}(\mathrm{sol},T)\le \texttt{ENNReal.ofReal}(C).
\]
\end{definition}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{definition}[Analytic bridge statement, Lean \texttt{AnalyticBridgeStatement}]\label{def:bridge}
The analytic bridge statement says: for every \(\nu>0\) and every smooth, periodic, divergence-free initial datum \(\uvec_0\), every maximal classical solution satisfies \(T^\star=\top\) and \(\texttt{gradIntegral}(\mathrm{sol},T)<\top\) for every \(T>0\).
\end{definition}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{proposition}[Lean \texttt{not\_hypothesisB}, \texttt{not\_BKMCriterion}]\label{prop:false}
(i) For every bound \(C_\star:\R\to\R\) there are a viscosity \(\nu\), an initial datum \(\uvec_0\), a maximal classical solution \(\mathrm{sol}\) and a time \(T>0\) with \(\texttt{ENNReal.ofReal}(C_\star(T))<\texttt{gradIntegral}(\mathrm{sol},T)\). Hence Hypothesis~B fails for every \(C_\star\).
(ii) There are a viscosity \(\nu\), an initial datum \(\uvec_0\) and a maximal classical solution with \(T^\star\neq\top\) and \(\int_{[0,T^\star)}^\texttt{-}\texttt{ENNReal.ofReal}(\texttt{gradLinf}(\uvec(t)))\,dt\neq\top\). Hence \texttt{BKMCriterion} is false.
\end{proposition}
PAPER_QUOTE_END

PAPER_QUOTE_BEGIN
\begin{theorem}[Conditional equivalence, Lean \texttt{analyticBridge\_iff\_formB}]\label{thm:A}
If \texttt{BKMCriterionSmooth} holds, then Form~B per solution holds if and only if the analytic bridge statement holds.
\end{theorem}
PAPER_QUOTE_END

`formal_claim` is the conjunction of the statements of `ClassicalNS.analyticBridge_iff_formB`,
`ClassicalNS.not_hypothesisB` and `ClassicalNS.not_BKMCriterion`. `paper_claim` writes the
named BKM hypothesis (contrapositive form), Form B per solution, the analytic bridge
conclusion, and the two counterexample statements out in full. It does not name the repository
Props `HypothesisB`, `BKMCriterion`, `BKMCriterionSmooth`, `FormBPerSolution` or
`AnalyticBridgeStatement`, nor `formal_claim`.

Scope: CONDITIONAL on `BKMCriterionSmooth`, which is an assumption, not a theorem of this
development. The lock is not a proof of Clay Millennium Problem Statement (B).
-/

open ClassicalNS Set MeasureTheory
open scoped ContDiff

namespace TruthGate

-- TRUTH-GATE LOCK BEGIN
/-- The repository's main statement: Theorem A (`analyticBridge_iff_formB`), together with
`not_hypothesisB` and `not_BKMCriterion`. -/
def formal_claim : Prop :=
  (BKMCriterionSmooth → (FormBPerSolution ↔ AnalyticBridgeStatement)) ∧
    (∀ C_star : ℝ → ℝ, ¬ HypothesisB C_star) ∧ ¬ BKMCriterion

/-- The paper's Theorem thm:A and Proposition prop:false, written out from Definitions def:hypB,
def:bkmAll, def:bkm, def:formB and def:bridge. The named BKM hypothesis is transcribed in
contrapositive form; the two refutations are transcribed as explicit counterexamples. -/
def paper_claim : Prop :=
  ((∀ (ν : ℝ) (u0 : E3 → E3), ContDiff ℝ ∞ u0 →
    IsPeriodic u0 → (∀ x, divergence u0 x = 0) →
    ∀ sol : NSSolution ν u0,
      (∫⁻ t in Ico 0 sol.Tstar.toReal, ENNReal.ofReal (gradLinf (sol.u t))) ≠ ⊤ →
        sol.Tstar = ⊤) →
    ((∀ (ν : ℝ), 0 < ν → ∀ (u0 : E3 → E3), ContDiff ℝ ∞ u0 →
       IsPeriodic u0 → (∀ x, divergence u0 x = 0) →
       ∀ (sol : NSSolution ν u0) (T : ℝ), 0 < T →
         ∃ C : ℝ, gradIntegral sol T ≤ ENNReal.ofReal C) ↔
      (∀ (ν : ℝ), 0 < ν → ∀ (u0 : E3 → E3), ContDiff ℝ ∞ u0 →
        IsPeriodic u0 → (∀ x, divergence u0 x = 0) →
        ∀ sol : NSSolution ν u0,
          sol.Tstar = ⊤ ∧ ∀ T : ℝ, 0 < T → gradIntegral sol T < ⊤))) ∧
  (∀ C_star : ℝ → ℝ, ∃ (ν : ℝ) (u0 : E3 → E3) (sol : NSSolution ν u0) (T : ℝ),
    0 < T ∧ ENNReal.ofReal (C_star T) < gradIntegral sol T) ∧
  (∃ (ν : ℝ) (u0 : E3 → E3) (sol : NSSolution ν u0),
    sol.Tstar ≠ ⊤ ∧ (∫⁻ t in Ico 0 sol.Tstar.toReal, ENNReal.ofReal (gradLinf (sol.u t))) ≠ ⊤)

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  have hbkm : BKMCriterionSmooth ↔ (∀ (ν : ℝ) (u0 : E3 → E3), ContDiff ℝ ∞ u0 →
        IsPeriodic u0 → (∀ x, divergence u0 x = 0) →
        ∀ sol : NSSolution ν u0,
          (∫⁻ t in Ico 0 sol.Tstar.toReal, ENNReal.ofReal (gradLinf (sol.u t))) ≠ ⊤ →
            sol.Tstar = ⊤) := by
    constructor
    · intro bkm ν u0 hs hp hd sol hfin
      by_contra hne
      exact hfin (bkm hs hp hd sol hne)
    · intro h ν u0 hs hp hd sol hne
      by_contra hfin
      exact hne (h ν u0 hs hp hd sol hfin)
  have hhb : (∀ C_star : ℝ → ℝ, ¬ HypothesisB C_star) ↔
      (∀ C_star : ℝ → ℝ, ∃ (ν : ℝ) (u0 : E3 → E3) (sol : NSSolution ν u0) (T : ℝ),
        0 < T ∧ ENNReal.ofReal (C_star T) < gradIntegral sol T) := by
    constructor
    · intro h C_star
      by_contra hne
      apply h C_star
      intro ν u0 sol T hT
      by_contra hle
      exact hne ⟨ν, u0, sol, T, hT, not_le.1 hle⟩
    · intro h C_star hB
      obtain ⟨ν, u0, sol, T, hT, hlt⟩ := h C_star
      exact absurd (hB sol T hT) (not_le.2 hlt)
  have hnb : ¬ BKMCriterion ↔
      (∃ (ν : ℝ) (u0 : E3 → E3) (sol : NSSolution ν u0),
        sol.Tstar ≠ ⊤ ∧
          (∫⁻ t in Ico 0 sol.Tstar.toReal, ENNReal.ofReal (gradLinf (sol.u t))) ≠ ⊤) := by
    constructor
    · intro h
      by_contra hne
      apply h
      intro ν u0 sol hT
      by_contra hfin
      exact hne ⟨ν, u0, sol, hT, hfin⟩
    · rintro ⟨ν, u0, sol, hT, hfin⟩ bkm
      exact hfin (bkm sol hT)
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨fun hb => h1 (hbkm.2 hb), hhb.1 h2, hnb.1 h3⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨fun bkm => h1 (hbkm.1 bkm), hhb.2 h2, hnb.2 h3⟩
-- TRUTH-GATE LOCK END

theorem formal_claim_holds : formal_claim :=
  ⟨ClassicalNS.analyticBridge_iff_formB, ClassicalNS.not_hypothesisB, ClassicalNS.not_BKMCriterion⟩

theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end TruthGate
