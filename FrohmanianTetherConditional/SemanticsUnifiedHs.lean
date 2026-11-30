/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import FrohmanianTetherConditional.ClassicalNS

/-!
# Truth Gate: lock for the companion `formB_Hs_bound` paragraph of the Unified paper

PAPER_PATH: paper/Frohmanian_Tether_Unified.tex
PAPER_SHA256: 952eff8ad84bf7910ec13354b47732166b08e8ec722c43fb5b0a3558f79995e7
PAPER_SECTION: Section 2 "The Lean hypotheses and the certified implication", the companion paragraph on formB_Hs_bound

PAPER_QUOTE_BEGIN
A companion Lean theorem, \texttt{formB\_Hs\_bound}, gives a direct \(H^s\)-style bound under the additional named hypothesis \texttt{KatoPonceEnergy} (a cited Kato--Ponce energy inequality on genuine solutions, not proved in Lean): if Form~B per solution and \texttt{BKMCriterionSmooth} hold, then for every smooth, periodic, divergence-free initial datum \(\uvec_0\), every maximal classical solution and every \(T>0\) there is a real number \(C\) such that on \([0,T]\),
\[
\texttt{HsR}(s,\uvec(t))\le \texttt{HsR}(s,\uvec_0)\exp\bigl(C_s\max(C,0)\bigr).
\]
The content of that bound for a zero dummy norm is trivial (\texttt{kp\_trivial}); its intended content is for a true \(H^s\) norm, which Mathlib does not yet supply on \(\T^3\).
PAPER_QUOTE_END

`formal_claim_hsbound` is the statement of `ClassicalNS.formB_Hs_bound`.
`paper_claim_hsbound` writes the named hypotheses and the bound out from the
English of that paragraph, with membership in `[0,T]` written as `0 ≤ t ∧ t ≤ T`,
Form B per solution written out, and the named BKM hypothesis in contrapositive form.
-/

open ClassicalNS Set MeasureTheory
open scoped ContDiff intervalIntegral

namespace TruthGateUnifiedHs

-- TRUTH-GATE LOCK BEGIN
def formal_claim_hsbound : Prop :=
  ∀ {HsR : ℝ → (E3 → E3) → ℝ} {s C_s : ℝ}, KatoPonceEnergy HsR s C_s →
    FormBPerSolution → BKMCriterionSmooth →
      ∀ {ν : ℝ} {u0 : E3 → E3}, ContDiff ℝ ∞ u0 → IsPeriodic u0 →
        (∀ x, divergence u0 x = 0) →
        ∀ (sol : NSSolution ν u0) (T : ℝ), 0 < T →
          ∃ C : ℝ, ∀ t ∈ Icc 0 T, HsR s (sol.u t) ≤ HsR s u0 * Real.exp (C_s * max C 0)

def paper_claim_hsbound : Prop :=
  ∀ (HsR : ℝ → (E3 → E3) → ℝ) (s C_s : ℝ),
    (∀ f, 0 ≤ HsR s f) → 0 ≤ C_s →
    (∀ {ν : ℝ} {u0 : E3 → E3} (sol : NSSolution ν u0) (T : ℝ),
      0 ≤ T → ENNReal.ofReal T < sol.Tstar →
        ContinuousOn (fun t => HsR s (sol.u t)) (Icc 0 T)) →
    (∀ {ν : ℝ} {u0 : E3 → E3} (sol : NSSolution ν u0) (t : ℝ),
      t ∈ lifespan sol.Tstar →
        HsR s (sol.u t) ≤
          HsR s u0 + ∫ τ in (0 : ℝ)..t, C_s * gradLinf (sol.u τ) * HsR s (sol.u τ)) →
    (∀ (ν : ℝ), 0 < ν → ∀ (u0 : E3 → E3), ContDiff ℝ ∞ u0 →
      IsPeriodic u0 → (∀ x, divergence u0 x = 0) →
      ∀ (sol : NSSolution ν u0) (T : ℝ), 0 < T →
        ∃ C : ℝ, gradIntegral sol T ≤ ENNReal.ofReal C) →
    (∀ (ν : ℝ) (u0 : E3 → E3), ContDiff ℝ ∞ u0 →
      IsPeriodic u0 → (∀ x, divergence u0 x = 0) →
      ∀ sol : NSSolution ν u0,
        (∫⁻ t in Ico 0 sol.Tstar.toReal, ENNReal.ofReal (gradLinf (sol.u t))) ≠ ⊤ →
          sol.Tstar = ⊤) →
    ∀ (ν : ℝ) (u0 : E3 → E3), ContDiff ℝ ∞ u0 → IsPeriodic u0 →
      (∀ x, divergence u0 x = 0) →
      ∀ (sol : NSSolution ν u0) (T : ℝ), 0 < T →
        ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t ∧ t ≤ T →
          HsR s (sol.u t) ≤ HsR s u0 * Real.exp (C_s * max C 0)

theorem intended_correspondence_hsbound :
    formal_claim_hsbound ↔ paper_claim_hsbound := by
  constructor
  · intro hf HsR s C_s hnn hC hcont hE hB' hBKM' ν u0 hs hp hd sol T hTpos
    have kp : KatoPonceEnergy HsR s C_s :=
      { HsR_nonneg := hnn, C_s_nonneg := hC, HsR_cont := hcont, energy := hE }
    have bkm : BKMCriterionSmooth := fun {ν} {u0} hs' hp' hd' sol' hne => by
      by_contra hfin
      exact hne (hBKM' ν u0 hs' hp' hd' sol' hfin)
    obtain ⟨C, hCb⟩ := hf kp hB' bkm hs hp hd sol T hTpos
    exact ⟨C, fun t ht => hCb t ⟨ht.1, ht.2⟩⟩
  · intro hpc HsR s C_s kp hB bkm ν u0 hs hp hd sol T hTpos
    have hBKM' : (∀ (ν : ℝ) (u0 : E3 → E3), ContDiff ℝ ∞ u0 →
          IsPeriodic u0 → (∀ x, divergence u0 x = 0) →
          ∀ sol : NSSolution ν u0,
            (∫⁻ t in Ico 0 sol.Tstar.toReal, ENNReal.ofReal (gradLinf (sol.u t))) ≠ ⊤ →
              sol.Tstar = ⊤) := by
      intro ν' u0' hs' hp' hd' sol' hfin
      by_contra hne
      exact hfin (bkm hs' hp' hd' sol' hne)
    obtain ⟨C, hCb⟩ := hpc HsR s C_s kp.HsR_nonneg kp.C_s_nonneg kp.HsR_cont kp.energy hB hBKM'
      ν u0 hs hp hd sol T hTpos
    exact ⟨C, fun t ht => hCb t ⟨ht.1, ht.2⟩⟩
-- TRUTH-GATE LOCK END

theorem formal_claim_hsbound_holds : formal_claim_hsbound :=
  @ClassicalNS.formB_Hs_bound

theorem paper_claim_hsbound_holds : paper_claim_hsbound :=
  intended_correspondence_hsbound.mp formal_claim_hsbound_holds

end TruthGateUnifiedHs
