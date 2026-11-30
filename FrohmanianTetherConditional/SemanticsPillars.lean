/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import FrohmanianTetherConditional.ClassicalNS

/-!
# Truth Gate: semantics lock for the Three Pillars note (see `TRUTH_GATE.md`)

PAPER_PATH: paper/Three_Pillars_NS.tex
PAPER_SHA256: e98a58c50ee3d13ade6045535e13121afb23136cdedda616981c03efc2b5c83e
PAPER_SECTION: Section 1 "The Lean-certified equivalence", Theorem thm:conditional

Locked paper claim: Theorem `thm:conditional` ("Conditional equivalence"). The
hypothesis and the two equivalent statements are independently transcribed from the English of
that theorem.

PAPER_QUOTE_BEGIN
\begin{theorem}[Conditional equivalence]\label{thm:conditional}
Suppose Lean's \texttt{BKMCriterionSmooth} holds: for every viscosity \(\nu\) and every smooth, periodic, divergence-free initial datum, every maximal classical solution (an object of type \texttt{NSSolution}) with \(T^\star\neq\top\) has \(\int_{[0,T^\star)}^\texttt{-}\texttt{ENNReal.ofReal}(\texttt{gradLinf}(\mathbf{u}(t)))\,dt=\top\). Then the following are equivalent: (a) for every viscosity \(\nu>0\), every smooth, periodic, divergence-free initial datum, every maximal classical solution and every \(T>0\), there is a real number \(C\) with \(\texttt{gradIntegral}(\mathrm{sol},T)\le\texttt{ENNReal.ofReal}(C)\); (b) for every viscosity \(\nu>0\) and every smooth, periodic, divergence-free initial datum, every maximal classical solution is global (\(T^\star=\top\)) and has \(\texttt{gradIntegral}(\mathrm{sol},T)<\top\) for every \(T>0\).
\end{theorem}
PAPER_QUOTE_END

`formal_claim_conditional` is the statement of `ClassicalNS.analyticBridge_iff_formB`.
`paper_claim_conditional` writes the hypotheses and the conclusion out from the
English of `thm:conditional`. The named BKM hypothesis is transcribed in
contrapositive form. It does not name the repository Props `BKMCriterionSmooth`,
`FormBPerSolution` or `AnalyticBridgeStatement`.

Scope: CONDITIONAL on `BKMCriterionSmooth`, which is an assumption. Kato local existence,
Fujita--Kato small-data global regularity, and the Beale--Kato--Majda criterion itself are
not formalized and are not locked.
-/

open ClassicalNS Set MeasureTheory
open scoped ContDiff

namespace TruthGatePillars

-- TRUTH-GATE LOCK BEGIN
def formal_claim_conditional : Prop :=
  BKMCriterionSmooth → (FormBPerSolution ↔ AnalyticBridgeStatement)

def paper_claim_conditional : Prop :=
  (∀ (ν : ℝ) (u0 : E3 → E3), ContDiff ℝ ∞ u0 →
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
          sol.Tstar = ⊤ ∧ ∀ T : ℝ, 0 < T → gradIntegral sol T < ⊤))

theorem intended_correspondence_conditional : formal_claim_conditional ↔ paper_claim_conditional := by
  constructor
  · intro hf hBKM'
    have bkm : BKMCriterionSmooth := fun {ν} {u0} hs' hp' hd' sol' hne => by
      by_contra hfin
      exact hne (hBKM' ν u0 hs' hp' hd' sol' hfin)
    exact hf bkm
  · intro hpc bkm
    refine hpc ?_
    intro ν' u0' hs' hp' hd' sol' hfin
    by_contra hne
    exact hfin (bkm hs' hp' hd' sol' hne)
-- TRUTH-GATE LOCK END

theorem formal_claim_conditional_holds : formal_claim_conditional :=
  ClassicalNS.analyticBridge_iff_formB

theorem paper_claim_conditional_holds : paper_claim_conditional :=
  intended_correspondence_conditional.mp formal_claim_conditional_holds

end TruthGatePillars
