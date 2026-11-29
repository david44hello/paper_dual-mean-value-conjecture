/-
DualSmale — Lemma 2.3 Schwarz-Pick lower bound and full Proposition 3.2 radial tail bound.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.LemniscateConnected
public import DualSmale.Proofs.Section3Macro
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Part 1: Lemma 2.3 Schwarz-Pick Lower Bound -/

/-- Schwarz–Pick lower bound on `g(z) = B(z) / z` in Lemma 2.3:
    if `g : 𝔻 → 𝔻̄` is holomorphic with `b = |g(0)| > 2 r / (1 + r²)` (`0 < r < 1`),
    then `|g(z)| ≥ (b - r) / (1 - b r) > 0` on `{|z| ≤ r}` and `|z g(z)| > r²` on `{|z| = r}`. -/
theorem lemma_2_3_blaschke_schwarz_pick_lower (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_maps : MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1))
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hb : 2 * r / (1 + r ^ 2) < ‖g 0‖) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) r, (‖g 0‖ - r) / (1 - ‖g 0‖ * r) ≤ ‖g z‖ ∧ g z ≠ 0) ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) r, r ^ 2 < ‖z * g z‖) := by
  set w₀ : ℂ := g 0
  set b : ℝ := ‖w₀‖
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hb_le1 : b ≤ 1 := by
    simpa [b, w₀, Metric.mem_closedBall, dist_zero_right] using hg_maps h0_mem
  have hr_lt_frac : r < 2 * r / (1 + r ^ 2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 1 + r ^ 2)]
    have : 0 < r * (1 - r ^ 2) := mul_pos hr0 (by nlinarith)
    linarith
  have hr_lt_b : r < b := lt_trans hr_lt_frac hb
  have h1m_pos : 0 < 1 - b * r := by nlinarith
  have hfrac_pos : 0 < (b - r) / (1 - b * r) := div_pos (by linarith) h1m_pos
  have hlower_all : ∀ z ∈ Metric.closedBall (0 : ℂ) r, (b - r) / (1 - b * r) ≤ ‖g z‖ := by
    intro z hz
    have hz_norm : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    rcases eq_or_lt_of_le hb_le1 with hb1 | hb_lt1
    · -- Maximum modulus case: `‖g 0‖ = 1` forces `g` constant on `ball 0 1`
      have hmax : IsMaxOn (norm ∘ g) (Metric.ball (0 : ℂ) 1) 0 := by
        intro u hu
        simp only [Function.comp_apply]
        have hu_le : ‖g u‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_maps hu
        rw [show ‖g 0‖ = 1 from hb1]
        exact hu_le
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hg_diff h0_mem hmax
      have hgz : g z = w₀ := hconst hz_ball
      rw [hgz, show ‖w₀‖ = 1 from hb1, hb1]
      have h1mr : 1 - 1 * r ≠ 0 := by linarith
      field_simp [h1mr]
      exact le_rfl
    · -- Interior case: `b < 1`, apply Schwarz lemma to Möbius composition `h`
      set h : ℂ → ℂ := fun u => (g u - w₀) / (1 - star w₀ * g u)
      have hden_ne : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - star w₀ * g u ≠ 0 := by
        intro u hu
        have hgu : ‖g u‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_maps hu
        have hmul_lt : ‖star w₀ * g u‖ < 1 := by
          rw [norm_mul, norm_star]
          calc
            b * ‖g u‖ ≤ b * 1 := mul_le_mul_of_nonneg_left hgu (norm_nonneg _)
            _ = b := mul_one b
            _ < 1 := hb_lt1
        intro h0
        have h1 : star w₀ * g u = 1 := sub_eq_zero.mp h0 |>.symm
        rw [h1, norm_one] at hmul_lt
        exact lt_irrefl 1 hmul_lt
      have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
        dsimp [h]
        exact (hg_diff.sub (differentiableOn_const w₀)).div
          ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (star w₀)).mul hg_diff))
          hden_ne
      have hh_maps : MapsTo h (Metric.ball 0 1) (Metric.closedBall 0 1) := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp [h]
        rw [norm_div]
        have hden_pos : 0 < ‖1 - star w₀ * g u‖ := norm_pos_iff.mpr (hden_ne u hu)
        refine (div_le_one hden_pos).mpr ?_
        have hgu : ‖g u‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_maps hu
        have hsq_diff : ‖1 - star w₀ * g u‖ ^ 2 - ‖g u - w₀‖ ^ 2 =
            (1 - ‖w₀‖ ^ 2) * (1 - ‖g u‖ ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          ring
        have hnn : 0 ≤ (1 - ‖w₀‖ ^ 2) * (1 - ‖g u‖ ^ 2) := by
          have h1 : 0 ≤ 1 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
          have h2 : 0 ≤ 1 - ‖g u‖ ^ 2 := by nlinarith [norm_nonneg (g u)]
          exact mul_nonneg h1 h2
        have hsq_le : ‖g u - w₀‖ ^ 2 ≤ ‖1 - star w₀ * g u‖ ^ 2 := by linarith
        nlinarith [norm_nonneg (g u - w₀), norm_nonneg (1 - star w₀ * g u)]
      have hh0 : h 0 = 0 := by
        dsimp [h, w₀]
        simp
      have hschwarz : ‖h z‖ ≤ ‖z‖ :=
        Complex.norm_le_norm_of_mapsTo_ball hh_diff hh_maps hh0
          (by simpa [Metric.mem_ball, dist_zero_right] using hz_ball)
      have hhz_le : ‖h z‖ ≤ r := le_trans hschwarz hz_norm
      have hden_pos : 0 < ‖1 - star w₀ * g z‖ := norm_pos_iff.mpr (hden_ne z hz_ball)
      have hratio : ‖g z - w₀‖ ≤ r * ‖1 - star w₀ * g z‖ := by
        have hdiv : ‖g z - w₀‖ / ‖1 - star w₀ * g z‖ ≤ r := by
          simpa [h, norm_div] using hhz_le
        exact (div_le_iff₀ hden_pos).mp hdiv
      have hsq : ‖g z - w₀‖ ^ 2 ≤ r ^ 2 * ‖1 - star w₀ * g z‖ ^ 2 := by
        have h1 : ‖g z - w₀‖ ^ 2 ≤ (r * ‖1 - star w₀ * g z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hratio 2
        simpa [mul_pow] using h1
      set x : ℝ := ‖g z‖
      have hre_le : (star w₀ * g z).re ≤ b * x := by
        calc
          (star w₀ * g z).re ≤ ‖star w₀ * g z‖ := Complex.re_le_norm _
          _ = b * x := by rw [norm_mul, norm_star]
      have hexp1 : ‖g z - w₀‖ ^ 2 = x ^ 2 - 2 * (star w₀ * g z).re + b ^ 2 := by
        dsimp [x, b]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      have hexp2 : ‖1 - star w₀ * g z‖ ^ 2 = 1 - 2 * (star w₀ * g z).re + b ^ 2 * x ^ 2 := by
        dsimp [x, b]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hexp1, hexp2] at hsq
      have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
      have hquad : ((1 - b * r) * x - (b - r)) * ((1 + b * r) * x - (b + r)) ≤ 0 := by
        have hid :
            ((1 - b * r) * x - (b - r)) * ((1 + b * r) * x - (b + r)) =
              (x ^ 2 - 2 * (star w₀ * g z).re + b ^ 2 -
                r ^ 2 * (1 - 2 * (star w₀ * g z).re + b ^ 2 * x ^ 2)) -
              2 * (1 - r ^ 2) * (b * x - (star w₀ * g z).re) := by
          ring
        rw [hid]
        nlinarith
      by_contra hlt
      push Not at hlt
      have hf1 : (1 - b * r) * x - (b - r) < 0 := by
        have := (lt_div_iff₀ h1m_pos).mp hlt
        linarith
      have hbr_pos : 0 < 1 + b * r := by positivity
      have hlt2 : x < (b + r) / (1 + b * r) := by
        have hcomp : (b - r) / (1 - b * r) < (b + r) / (1 + b * r) := by
          rw [div_lt_div_iff₀ h1m_pos hbr_pos]
          have : 0 < 2 * r * (1 - b ^ 2) := mul_pos (by positivity) (by nlinarith [norm_nonneg w₀])
          linarith
        exact lt_trans hlt hcomp
      have hf2 : (1 + b * r) * x - (b + r) < 0 := by
        have := (lt_div_iff₀ hbr_pos).mp hlt2
        linarith
      have hprod_pos : 0 < ((1 - b * r) * x - (b - r)) * ((1 + b * r) * x - (b + r)) :=
        mul_pos_of_neg_of_neg hf1 hf2
      linarith
  refine ⟨?_, ?_⟩
  · intro z hz
    have hle := hlower_all z hz
    refine ⟨hle, ?_⟩
    exact norm_pos_iff.mp (lt_of_lt_of_le hfrac_pos hle)
  · intro z hz
    have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
    have hle := hlower_all z hz_cb
    have hstrict : r < (b - r) / (1 - b * r) := by
      rw [lt_div_iff₀ h1m_pos]
      have h1 : 2 * r < b * (1 + r ^ 2) := (div_lt_iff₀ (by positivity : 0 < 1 + r ^ 2)).mp hb
      linarith
    rw [norm_mul, hz_norm]
    calc
      r ^ 2 = r * r := sq r
      _ < r * ((b - r) / (1 - b * r)) := mul_lt_mul_of_pos_left hstrict hr0
      _ ≤ r * ‖g z‖ := mul_le_mul_of_nonneg_left hle (le_of_lt hr0)

/-! ### Part 2: Full Proposition 3.2 Radial Tail Bound -/

private def chebPolyDeep : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * chebPolyDeep (n + 1) - chebPolyDeep n

private lemma chebPolyDeep_natDegree_le : ∀ n : ℕ, (chebPolyDeep n).natDegree ≤ n
  | 0 => by simp [chebPolyDeep]
  | 1 => by simp [chebPolyDeep]
  | n + 2 => by
    simp only [chebPolyDeep]
    have h1 := chebPolyDeep_natDegree_le (n + 1)
    have h2 := chebPolyDeep_natDegree_le n
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h2X : (2 * X : ℝ[X]).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    omega

private lemma chebPolyDeep_eval_cos : ∀ (n : ℕ) (θ : ℝ),
    (chebPolyDeep n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebPolyDeep]
  | 1, θ => by simp [chebPolyDeep]
  | n + 2, θ => by
    simp only [chebPolyDeep, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebPolyDeep_eval_cos (n + 1) θ, chebPolyDeep_eval_cos n θ]
    have h1 : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

private lemma chebPolyDeep_eval_cosh : ∀ (n : ℕ) (η : ℝ),
    (chebPolyDeep n).eval (Real.cosh η) = Real.cosh ((n : ℝ) * η)
  | 0, η => by simp [chebPolyDeep]
  | 1, η => by simp [chebPolyDeep]
  | n + 2, η => by
    simp only [chebPolyDeep, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebPolyDeep_eval_cosh (n + 1) η, chebPolyDeep_eval_cosh n η]
    have h1 : (((n + 2 : ℕ) : ℝ) * η) = ((n + 1 : ℕ) : ℝ) * η + η := by push_cast; ring
    have h2 : ((n : ℝ) * η) = ((n + 1 : ℕ) : ℝ) * η - η := by push_cast; ring
    rw [h1, h2, Real.cosh_add, Real.cosh_sub]
    ring

private lemma chebPolyDeep_monotoneOn_Ici (n : ℕ) :
    ∀ {x y : ℝ}, 1 ≤ x → x ≤ y → (chebPolyDeep n).eval x ≤ (chebPolyDeep n).eval y := by
  intro x y hx hxy
  rw [← Real.cosh_arcosh hx, ← Real.cosh_arcosh (le_trans hx hxy),
    chebPolyDeep_eval_cosh, chebPolyDeep_eval_cosh]
  have hα0 : 0 ≤ Real.arcosh x := Real.arcosh_nonneg hx
  have hαβ : Real.arcosh x ≤ Real.arcosh y := by
    unfold Real.arcosh
    apply Real.log_le_log (by have := Real.sqrt_nonneg (x ^ 2 - 1); linarith)
    have h1 : x ^ 2 - 1 ≤ y ^ 2 - 1 := by nlinarith
    linarith [Real.sqrt_le_sqrt h1]
  have hnα0 : 0 ≤ (n : ℝ) * Real.arcosh x := by positivity
  have hnαβ : (n : ℝ) * Real.arcosh x ≤ (n : ℝ) * Real.arcosh y :=
    mul_le_mul_of_nonneg_left hαβ (Nat.cast_nonneg n)
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea : 1 ≤ Real.exp ((n : ℝ) * Real.arcosh x) := Real.one_le_exp hnα0
  have heb : Real.exp ((n : ℝ) * Real.arcosh x) ≤ Real.exp ((n : ℝ) * Real.arcosh y) :=
    Real.exp_le_exp.mpr hnαβ
  have hea_pos : 0 < Real.exp ((n : ℝ) * Real.arcosh x) := Real.exp_pos _
  have heb_pos : 0 < Real.exp ((n : ℝ) * Real.arcosh y) := Real.exp_pos _
  have hdiff :
      (Real.exp ((n : ℝ) * Real.arcosh y) + (Real.exp ((n : ℝ) * Real.arcosh y))⁻¹) -
        (Real.exp ((n : ℝ) * Real.arcosh x) + (Real.exp ((n : ℝ) * Real.arcosh x))⁻¹) =
      (Real.exp ((n : ℝ) * Real.arcosh y) - Real.exp ((n : ℝ) * Real.arcosh x)) *
        (Real.exp ((n : ℝ) * Real.arcosh x) * Real.exp ((n : ℝ) * Real.arcosh y) - 1) /
        (Real.exp ((n : ℝ) * Real.arcosh x) * Real.exp ((n : ℝ) * Real.arcosh y)) := by
    field_simp [ne_of_gt hea_pos, ne_of_gt heb_pos]
    ring
  have hge0 : 0 ≤ (Real.exp ((n : ℝ) * Real.arcosh y) - Real.exp ((n : ℝ) * Real.arcosh x)) *
      (Real.exp ((n : ℝ) * Real.arcosh x) * Real.exp ((n : ℝ) * Real.arcosh y) - 1) /
      (Real.exp ((n : ℝ) * Real.arcosh x) * Real.exp ((n : ℝ) * Real.arcosh y)) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

private lemma lagrange_interpolation_deep {F : Type*} [Field F] {d : ℕ}
    (P : F[X]) (hdeg : P.natDegree ≤ d) (w : Fin (d + 1) → F) (hinj : Function.Injective w) :
    P = ∑ j : Fin (d + 1),
      C (P.eval (w j)) * ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k))) := by
  set L : F[X] := ∑ j : Fin (d + 1),
    C (P.eval (w j)) * ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k)))
  have hL_deg : L.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, ?_⟩
    intro j _
    simp only [Function.comp_apply]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hterm : ∀ k ∈ Finset.univ.erase j,
        (C (w j - w k)⁻¹ * (X - C (w k))).natDegree ≤ 1 := by
      intro k _
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
    calc
      ∑ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k))).natDegree
          ≤ ∑ _k ∈ Finset.univ.erase j, (1 : ℕ) :=
            Finset.sum_le_sum (f := fun k => (C (w j - w k)⁻¹ * (X - C (w k))).natDegree)
              (g := fun _ => (1 : ℕ)) hterm
      _ = (Finset.univ.erase j).card := by simp
      _ = d := by simp [Finset.card_erase_of_mem]
  have hLeval : ∀ i : Fin (d + 1), L.eval (w i) = P.eval (w i) := by
    intro i
    dsimp [L]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod1 : ∏ k ∈ Finset.univ.erase i,
          (C (w i - w k)⁻¹ * (X - C (w k))).eval (w i) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hne : w i - w k ≠ 0 := sub_ne_zero.mpr (fun h => hki (hinj h.symm))
        simp [inv_mul_cancel₀ hne]
      rw [hprod1, mul_one]
    · intro j _ hji
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have hzero : ∏ k ∈ Finset.univ.erase j,
          (C (w j - w k)⁻¹ * (X - C (w k))).eval (w i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hzero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  by_contra hne
  have hdiff_ne : P - L ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : (P - L).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le P L) (max_le hdeg hL_deg)
  have hroots_sub : Finset.image w Finset.univ ⊆ (P - L).roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hLeval i, sub_self]
  have hcard1 : (Finset.image w Finset.univ).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard2 : (P - L).roots.toFinset.card ≤ (P - L).roots.card := Multiset.toFinset_card_le _
  have hcard3 : (P - L).roots.card ≤ (P - L).natDegree := Polynomial.card_roots' _
  have hcard_le : (Finset.image w Finset.univ).card ≤ (P - L).roots.toFinset.card :=
    Finset.card_le_card hroots_sub
  omega

private lemma poly_deriv_zero_le_div_radius_deep {d : ℕ} (hd : 1 ≤ d)
    (P : ℂ[X]) (hdeg : P.natDegree ≤ d) {r M : ℝ} (hr : 0 < r)
    (hbound : ∀ z : ℂ, ‖z‖ = r → ‖P.eval z‖ ≤ M) :
    ‖P.derivative.eval 0‖ ≤ M / r := by
  set N : ℕ := d + 1
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    have hre : (2 * Real.pi * Complex.I / (N : ℂ)).re = 0 := by
      have : (2 * Real.pi * Complex.I / (N : ℂ)) =
          (((2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hζ_pow_N : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hNC_ne]
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_pow_ne1 : ∀ k : ℕ, 0 < k → k < N → ζ ^ k ≠ 1 := by
    intro k hk0 hkN h1
    dsimp [ζ] at h1
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        (((2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (n : ℂ) * (2 * Real.pi * Complex.I) =
        ((((n : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, h2] at hn
    have him := congr_arg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at him
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hkn : (k : ℝ) / (N : ℝ) = (n : ℝ) := by
      have : 2 * Real.pi * ((k : ℝ) / (N : ℝ)) = 2 * Real.pi * (n : ℝ) := by
        rw [← mul_div_assoc, him]; ring
      exact mul_left_cancel₀ (ne_of_gt hpi) this
    have hlt1 : (k : ℝ) / (N : ℝ) < 1 := (div_lt_one hNR_pos).mpr (Nat.cast_lt.mpr hkN)
    have hgt0 : 0 < (k : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hk0) hNR_pos
    have hn_gt : (0 : ℤ) < n := by exact_mod_cast (hkn ▸ hgt0)
    have hn_lt : n < (1 : ℤ) := by exact_mod_cast (hkn ▸ hlt1)
    omega
  have hgeom : ∀ j : ℕ, j ≤ d →
      ∑ m ∈ Finset.range N, (ζ ^ j) ^ m * (ζ⁻¹) ^ m = if j = 1 then (N : ℂ) else 0 := by
    intro j hj
    have hprod_eq : ∀ m : ℕ, (ζ ^ j) ^ m * (ζ⁻¹) ^ m = (ζ ^ j * ζ⁻¹) ^ m := fun m =>
      (mul_pow _ _ m).symm
    simp_rw [hprod_eq]
    by_cases hj1 : j = 1
    · subst hj1
      have hζne : ζ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
      simp [pow_one, mul_inv_cancel₀ hζne]
    · simp only [hj1, ↓reduceIte]
      set q : ℂ := ζ ^ j * ζ⁻¹
      have hqN : q ^ N = 1 := by
        dsimp [q]
        rw [mul_pow, ← pow_mul, mul_comm j N, pow_mul, hζ_pow_N, one_pow, one_mul,
          inv_pow, hζ_pow_N, inv_one]
      have hq_ne1 : q ≠ 1 := by
        intro h1
        have hζne : ζ ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
        by_cases hj0 : j = 0
        · subst hj0
          dsimp [q] at h1
          rw [pow_zero, one_mul, inv_eq_one] at h1
          exact hζ_pow_ne1 1 (by omega) (by omega) (by simpa using h1)
        · have hq_eq : q = ζ ^ (j - 1) := by
            dsimp [q]
            have hsplit : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hsplit, pow_succ]
            rw [mul_assoc, mul_inv_cancel₀ hζne, mul_one]
          rw [hq_eq] at h1
          exact hζ_pow_ne1 (j - 1) (by omega) (by omega) h1
      have hsum := geom_sum_mul q N
      rw [hqN, sub_self] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hq_ne1)
  have havg :
      ∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m =
        (N : ℂ) * (P.coeff 1 * (r : ℂ)) := by
    have hPsum : ∀ z : ℂ, P.eval z = ∑ j ∈ Finset.range (d + 1), P.coeff j * z ^ j := by
      intro z
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp_rw [hPsum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.range N, P.coeff j * ((r : ℂ) * ζ ^ m) ^ j * (ζ⁻¹) ^ m =
          if j = 1 then (N : ℂ) * (P.coeff 1 * (r : ℂ)) else 0 := by
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrew : ∀ m : ℕ,
          P.coeff j * ((r : ℂ) * ζ ^ m) ^ j * (ζ⁻¹) ^ m =
            (P.coeff j * (r : ℂ) ^ j) * ((ζ ^ j) ^ m * (ζ⁻¹) ^ m) := by
        intro m
        rw [mul_pow, ← pow_mul, mul_comm m j, pow_mul]
        ring
      simp_rw [hrew, ← Finset.mul_sum, hgeom j hjd]
      split_ifs with hj1
      · subst hj1; ring
      · ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (d + 1)) 1]
    have h1mem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    simp [h1mem]
  have hderiv0 : P.derivative.eval 0 = P.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hderiv0, le_div_iff₀ hr]
  have hnorm_eq :
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ =
        (N : ℝ) * (‖P.coeff 1‖ * r) := by
    rw [havg, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr)]
  have hnorm_le :
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ ≤ (N : ℝ) * M := by
    calc
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖
          ≤ ∑ m ∈ Finset.range N, ‖P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range N, M := by
          apply Finset.sum_le_sum
          intro m _
          rw [norm_mul, norm_pow, norm_inv, hζ_norm, inv_one, one_pow, mul_one]
          apply hbound
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
            norm_pow, hζ_norm, one_pow, mul_one]
      _ = (N : ℝ) * M := by simp
  rw [hnorm_eq] at hnorm_le
  nlinarith

/-- Single-factor Jensen circle average identity `circleAverage (log ‖· - a‖) 0 r - log ‖a‖ = log⁺ (r / ‖a‖)`. -/
private lemma circleAverage_log_norm_sub_eq_logPos {a : ℂ} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z => Real.log ‖z - a‖) 0 r - Real.log ‖a‖ = logPos (r / ‖a‖) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (ne_of_gt hr)]
  simp only [zero_sub, norm_neg, Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
  change Real.log r + max 0 (Real.log (r⁻¹ * ‖a‖)) - Real.log ‖a‖ = logPos (r / ‖a‖)
  have hlog_inv : Real.log (r⁻¹ * ‖a‖) = Real.log ‖a‖ - Real.log r := by
    rw [Real.log_mul (ne_of_gt (inv_pos.mpr hr)) (ne_of_gt ha_pos), Real.log_inv]
    ring
  have hlog_div : Real.log (r / ‖a‖) = Real.log r - Real.log ‖a‖ :=
    Real.log_div (ne_of_gt hr) (ne_of_gt ha_pos)
  unfold logPos
  rw [hlog_inv, hlog_div]
  rcases le_or_gt ‖a‖ r with hle | hgt
  · have h1 : Real.log ‖a‖ - Real.log r ≤ 0 := by
      have := Real.log_le_log ha_pos hle; linarith
    have h2 : 0 ≤ Real.log r - Real.log ‖a‖ := by linarith
    rw [max_eq_left h1, max_eq_right h2]
    ring
  · have h1 : 0 ≤ Real.log ‖a‖ - Real.log r := by
      have := Real.log_le_log hr (le_of_lt hgt); linarith
    have h2 : Real.log r - Real.log ‖a‖ ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_left h2]
    ring

/-- Polynomial Jensen inequality for a complex polynomial `Q` with `Q(0) = 1`:
    if `‖Q(z)‖ ≤ B` on `{‖z‖ = r}` (`r > 0`, `B > 0`), then
    `∑_{c ∈ Q.roots} log⁺ (r / ‖c‖) ≤ log B`. -/
private lemma poly_jensen_le (Q : ℂ[X]) (hQ0 : Q.eval 0 = 1)
    {r B : ℝ} (hr : 0 < r) (_hB : 0 < B)
    (hbound : ∀ z : ℂ, ‖z‖ = r → ‖Q.eval z‖ ≤ B) :
    (Q.roots.map (fun c => logPos (r / ‖c‖))).sum ≤ Real.log B := by
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hQ0; exact zero_ne_one hQ0
  have hroots_ne0 : ∀ c ∈ Q.roots, c ≠ 0 := by
    intro c hc hc0
    subst hc0
    have hr0 : Q.eval 0 = 0 := (Polynomial.mem_roots hQ_ne).mp hc
    rw [hQ0] at hr0
    exact one_ne_zero hr0
  -- Enumerate Q.roots via a Fin list
  set L : List ℂ := Q.roots.toList
  have hL_coe : (L : Multiset ℂ) = Q.roots := Multiset.coe_toList Q.roots
  set m : ℕ := L.length
  set cs : Fin m → ℂ := fun i => L.get i
  have hcs_eq : ((List.ofFn cs : List ℂ) : Multiset ℂ) = Q.roots := by
    have : List.ofFn cs = L := List.ofFn_get L
    rw [this, hL_coe]
  have hcs_ne0 : ∀ i : Fin m, cs i ≠ 0 := by
    intro i
    apply hroots_ne0
    rw [← hcs_eq]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  -- Exact factorization Q(z) = ∏ i, (z - cs i) / (-cs i)
  have hQ_fac : ∀ z : ℂ, Q.eval z = ∏ i : Fin m, ((z - cs i) / (-cs i)) := by
    have hsp : Q.Splits := IsAlgClosed.splits Q
    have hprod_eval : ∀ z : ℂ, Q.eval z = Q.leadingCoeff * ∏ i : Fin m, (z - cs i) := by
      intro z
      have hf := congr_arg (fun p : ℂ[X] => p.eval z) hsp.eq_prod_roots
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, ← hcs_eq] at hf
      have hmap : (((List.ofFn cs : List ℂ) : Multiset ℂ).map (fun r => X - C r)).map
          (fun p => p.eval z) = ((List.ofFn (fun i : Fin m => z - cs i) : List ℂ) : Multiset ℂ) := by
        rw [Multiset.map_map, Multiset.map_coe, List.map_ofFn]
        congr 1
        ext i
        simp
      rw [hmap, Multiset.prod_coe, List.prod_ofFn] at hf
      exact hf
    have h0 := hprod_eval 0
    rw [hQ0] at h0
    simp only [zero_sub] at h0
    have hden_ne : (∏ i : Fin m, (-cs i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hcs_ne0 i))
    have hlead : Q.leadingCoeff = (∏ i : Fin m, (-cs i))⁻¹ := by
      have := congr_arg (fun w : ℂ => w * (∏ i : Fin m, (-cs i))⁻¹) h0
      simp only [one_mul, mul_assoc, mul_inv_cancel₀ hden_ne, mul_one] at this
      exact this.symm
    intro z
    rw [hprod_eval z, hlead, Finset.prod_div_distrib, div_eq_inv_mul]
  -- Pointwise equality outside the finite set of roots
  set F : ℂ → ℝ := fun z => ∑ i : Fin m, (Real.log ‖z - cs i‖ - Real.log ‖cs i‖)
  set G : ℂ → ℝ := fun z => if Q.eval z = 0 then Real.log B else Real.log ‖Q.eval z‖
  have hS_fin : ({z : ℂ | Q.eval z = 0}).Finite := by
    have hsub : {z : ℂ | Q.eval z = 0} ⊆ (Q.roots.toFinset : Set ℂ) := by
      intro z hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hz)
    exact (Q.roots.toFinset.finite_toSet).subset hsub
  have hFG_codisc : F =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] G := by
    have hcompl : ({z : ℂ | Q.eval z = 0})ᶜ ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |r|) := by
      rw [mem_codiscreteWithin]
      intro x _
      rw [Filter.disjoint_principal_right]
      have hfin : ({z : ℂ | Q.eval z = 0} \ {x}).Finite := hS_fin.sdiff
      have hopen : IsOpen ({z : ℂ | Q.eval z = 0} \ {x})ᶜ := hfin.isClosed.isOpen_compl
      have hx_in : x ∈ ({z : ℂ | Q.eval z = 0} \ {x})ᶜ := by simp
      have hmem : ({z : ℂ | Q.eval z = 0} \ {x})ᶜ ∩ {x}ᶜ ∈ 𝓝[≠] x :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hx_in)) self_mem_nhdsWithin
      refine Filter.mem_of_superset hmem ?_
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff,
        not_and, not_not] at hy ⊢
      intro _ hQy
      exact hy.2 (hy.1 hQy)
    filter_upwards [hcompl] with z hz
    have hQz_ne : Q.eval z ≠ 0 := hz
    dsimp [F, G]
    simp only [hQz_ne, ↓reduceIte]
    rw [hQ_fac z, norm_prod]
    have hterm_ne : ∀ i : Fin m, ‖(z - cs i) / (-cs i)‖ ≠ 0 := by
      intro i
      apply norm_ne_zero_iff.mpr
      intro h0
      apply hQz_ne
      rw [hQ_fac z]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [Real.log_prod (fun i _ => hterm_ne i)]
    apply Finset.sum_congr rfl
    intro i _
    have hnum_ne : ‖z - cs i‖ ≠ 0 := by
      intro h0
      apply hterm_ne i
      rw [norm_div, h0, zero_div]
    have hden_ne : ‖cs i‖ ≠ 0 := norm_ne_zero_iff.mpr (hcs_ne0 i)
    rw [norm_div, norm_neg, Real.log_div hnum_ne hden_ne]
  -- Circle integrability of each term `fun z => log ‖z - cs i‖ - log ‖cs i‖`
  have hint_term : ∀ i : Fin m, CircleIntegrable (fun z => Real.log ‖z - cs i‖ - Real.log ‖cs i‖) 0 r := by
    intro i
    have h1 : CircleIntegrable (fun z => Real.log ‖z - cs i‖) 0 r :=
      (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
    exact h1.sub (circleIntegrable_const _ _ _)
  have hint_F : CircleIntegrable F 0 r := by
    have hsum := CircleIntegrable.sum Finset.univ (fun i _ => hint_term i)
    have hfun : (∑ i : Fin m, fun z => Real.log ‖z - cs i‖ - Real.log ‖cs i‖) = F := by
      ext z; simp [F]
    rwa [hfun] at hsum
  have hint_G : CircleIntegrable G 0 r := by
    unfold CircleIntegrable at hint_F ⊢
    apply hint_F.congr_ae
    have hcod := circleMap_preimage_codiscrete (ne_of_gt hr) hFG_codisc
    exact ae_restrict_le_codiscreteWithin measurableSet_uIoc
      (codiscreteWithin_mono (by tauto) hcod)
  -- Evaluate circleAverage F 0 r = ∑ logPos(r / ‖cs i‖)
  have havg_F : Real.circleAverage F 0 r = (Q.roots.map (fun c => logPos (r / ‖c‖))).sum := by
    dsimp [F]
    rw [Real.circleAverage_fun_sum (fun i _ => hint_term i)]
    have hterm_eq : ∀ i : Fin m,
        Real.circleAverage (fun z => Real.log ‖z - cs i‖ - Real.log ‖cs i‖) 0 r =
          logPos (r / ‖cs i‖) := by
      intro i
      have h1 : CircleIntegrable (fun z => Real.log ‖z - cs i‖) 0 r :=
        (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
      have hsub_eq : (fun z => Real.log ‖z - cs i‖ - Real.log ‖cs i‖) =
          (fun z => Real.log ‖z - cs i‖) - (fun _ => Real.log ‖cs i‖) := rfl
      rw [hsub_eq, Real.circleAverage_sub h1 (circleIntegrable_const _ _ _), Real.circleAverage_const,
        circleAverage_log_norm_sub_eq_logPos (hcs_ne0 i) hr]
    simp_rw [hterm_eq]
    rw [← hcs_eq, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  -- Bound circleAverage G 0 r ≤ Real.log B
  have havg_G_le : Real.circleAverage G 0 r ≤ Real.log B := by
    apply Real.circleAverage_mono_on_of_le_circle hint_G
    intro z hz
    have hz_norm : ‖z‖ = r := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hz
    dsimp [G]
    split_ifs with h0
    · exact le_rfl
    · exact Real.log_le_log (norm_pos_iff.mpr h0) (hbound z hz_norm)
  rw [← havg_F, Real.circleAverage_congr_codiscreteWithin hFG_codisc (ne_of_gt hr)]
  exact havg_G_le

/-- Proposition 3.2 (`prop:radial-interp`, `eq:radial-tail`): radial Lagrange interpolation,
    Cauchy estimate, and Jensen's formula yield the full tail bound unconditionally. -/
theorem prop_3_2_radial_tail
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (s : ℝ) (hs : 0 < s) :
    let R := maxCritRadius P
    let X := (d : ℝ) * dualSmaleD0 P
    ((criticalCopies P).map (fun c => logPos (s / (‖c‖ / R)))).sum ≤
      Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) ∧
    Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) ≤
      Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s) := by
  have hConn := fun d' hd' P' hdeg' T' hT' => lemniscate_connected d' hd' P' hdeg' T' hT'
  dsimp only
  set R : ℝ := maxCritRadius P
  set Xv : ℝ := (d : ℝ) * dualSmaleD0 P
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Second conjunct immediately from `prop_3_2_arcosh_and_chebyshev_bounds`
  have hsecond :
      Real.log (Xv / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) ≤
        Real.log (Xv / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s) := by
    have har := prop_3_2_arcosh_and_chebyshev_bounds.1 s (le_of_lt hs)
    nlinarith
  -- Attain maxCritRadius and maxCritValue
  have hset := criticalPoints_eq_coe_finset hd hP.1
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
  obtain ⟨cR, hcR_mem, hcR_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖c‖) hne
  have hcR_crit : cR ∈ criticalPoints P := by rw [hset]; exact hcR_mem
  have hR_eq : R = ‖cR‖ := by
    have hgr : IsGreatest ((fun c : ℂ => ‖c‖) '' criticalPoints P) ‖cR‖ :=
      ⟨⟨cR, hcR_crit, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hcR_max c hc⟩
    exact hgr.csSup_eq
  have ha0 : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
  obtain ⟨_, _, hne0, _, hD_ge⟩ := dualSmaleD_attained d hd P hP.1 0 ha0
  have hR_pos : 0 < R := by rw [hR_eq]; exact norm_pos_iff.mpr (hne0 cR hcR_crit)
  obtain ⟨cM, hcM_mem, hcM_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖P.eval c‖) hne
  have hcM_crit : cM ∈ criticalPoints P := by rw [hset]; exact hcM_mem
  set M : ℝ := maxCritValue P
  have hM_eq : M = ‖P.eval cM‖ := by
    have hgr : IsGreatest ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P) ‖P.eval cM‖ :=
      ⟨⟨cM, hcM_crit, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hcM_max c hc⟩
    exact hgr.csSup_eq
  have hM_nn : 0 ≤ M := by rw [hM_eq]; exact norm_nonneg _
  have hM_ge : ∀ c ∈ criticalPoints P, ‖P.eval c‖ ≤ M := by
    intro c hc; rw [hM_eq]; rw [hset] at hc; exact hcM_max c hc
  have hM_le_DR : M ≤ dualSmaleD0 P * R := by
    rw [hM_eq]
    have hcM_pos : 0 < ‖cM‖ := norm_pos_iff.mpr (hne0 cM hcM_crit)
    have hsec : secantRatio P 0 cM = ‖P.eval cM‖ / ‖cM‖ := by
      unfold secantRatio
      rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one, norm_div]
    have h1 : ‖P.eval cM‖ / ‖cM‖ ≤ dualSmaleD0 P := by rw [← hsec]; exact hD_ge cM hcM_crit
    have h2 : ‖P.eval cM‖ ≤ dualSmaleD0 P * ‖cM‖ := (div_le_iff₀ hcM_pos).mp h1
    have hD_nn : 0 ≤ dualSmaleD0 P := le_trans (div_nonneg (norm_nonneg _) (le_of_lt hcM_pos)) h1
    have hcM_leR : ‖cM‖ ≤ R := by rw [hR_eq]; exact hcR_max cM hcM_mem
    exact le_trans h2 (mul_le_mul_of_nonneg_left hcM_leR hD_nn)
  -- Show 0 < Xv via Proposition 3.1 first display
  have hX_pos : 0 < Xv := by
    have hcheb := prop_3_1_chebyshev_first_display d hd P hP
    have hG_pos : 0 < critGeomMean P := by
      unfold critGeomMean
      rw [hP.1]
      apply Real.rpow_pos_of_pos
      apply Multiset.prod_pos
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨c, hc, rfl⟩
      have hne' := derivative_ne_zero_of_natDegree hd hP.1
      exact inv_pos.mpr (norm_pos_iff.mpr (hne0 c ((Polynomial.mem_roots hne').mp hc)))
    have hpos : 0 < ((R * critGeomMean P) / 4) ^ (d - 1) / 2 := by positivity
    exact lt_of_lt_of_le hpos hcheb
  -- Step 1: Radial Lagrange bound: for any T > M and any ζ with ‖ζ‖ ≤ 2 * s * R,
  -- ‖P.eval ζ‖ ≤ T * Real.exp (d * Real.arcosh (1 + 4 * s))
  set t : Fin (d + 1) → ℝ := fun j => R * (1 - Real.cos ((j : ℝ) * Real.pi / (d : ℝ))) / 2
  have ht_strictMono : StrictMono t := by
    intro i j hij
    dsimp [t]
    have h1 : (i : ℝ) * Real.pi / (d : ℝ) < (j : ℝ) * Real.pi / (d : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hd_pos
    have hi0 : 0 ≤ (i : ℝ) * Real.pi / (d : ℝ) := by positivity
    have hj_le : (j : ℝ) * Real.pi / (d : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hd_pos]
      have hj_le_d : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      nlinarith [Real.pi_pos]
    have hcos_lt := Real.strictAntiOn_cos ⟨hi0, le_trans (le_of_lt h1) hj_le⟩
      ⟨le_trans hi0 (le_of_lt h1), hj_le⟩ h1
    nlinarith
  have ht_range : ∀ j : Fin (d + 1), t j ∈ Set.Icc 0 R := by
    intro j
    dsimp [t]
    have h1 := Real.neg_one_le_cos ((j : ℝ) * Real.pi / (d : ℝ))
    have h2 := Real.cos_le_one ((j : ℝ) * Real.pi / (d : ℝ))
    constructor <;> nlinarith
  have hcheb_lagrange : ∀ u : ℝ, 0 ≤ u →
      ∑ j : Fin (d + 1), ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| =
        (chebPolyDeep d).eval (1 + 2 * u / R) := by
    intro u hu
    set F : ℝ[X] := (chebPolyDeep d).comp (1 - C (2 / R) * X)
    have hF_deg : F.natDegree ≤ d := by
      dsimp [F]
      refine le_trans Polynomial.natDegree_comp_le ?_
      have hlin : (1 - C (2 / R) * X : ℝ[X]).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        exact le_trans Polynomial.natDegree_mul_le (by simp)
      have hc := chebPolyDeep_natDegree_le d
      nlinarith
    have hF_eval : ∀ x : ℝ, F.eval x = (chebPolyDeep d).eval (1 - 2 * x / R) := by
      intro x
      dsimp [F]
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring_nf
    have hF_node : ∀ j : Fin (d + 1), F.eval (t j) = (-1 : ℝ) ^ (j : ℕ) := by
      intro j
      rw [hF_eval (t j)]
      have harg : 1 - 2 * t j / R = Real.cos ((j : ℝ) * Real.pi / (d : ℝ)) := by
        dsimp [t]; field_simp [ne_of_gt hR_pos]; ring
      rw [harg, chebPolyDeep_eval_cos]
      have hmul : (d : ℝ) * ((j : ℝ) * Real.pi / (d : ℝ)) = (j : ℝ) * Real.pi := by
        field_simp [ne_of_gt hd_pos]
      rw [hmul, Real.cos_nat_mul_pi]
    have hlag := congr_arg (fun p : ℝ[X] => p.eval (-u))
      (lagrange_interpolation_deep F hF_deg t ht_strictMono.injective)
    rw [hF_eval (-u)] at hlag
    have harg_u : 1 - 2 * (-u) / R = 1 + 2 * u / R := by ring
    rw [harg_u] at hlag
    rw [hlag, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hF_node j, Polynomial.eval_prod]
    have hfactor : ∀ k ∈ Finset.univ.erase j,
        (C (t j - t k)⁻¹ * (X - C (t k))).eval (-u) =
          (if k < j then (1 : ℝ) else -1) * (-1 : ℝ) * ((u + t k) / |t j - t k|) := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      split_ifs with hlt
      · have hpos : 0 < t j - t k := sub_pos.mpr (ht_strictMono hlt)
        rw [abs_of_pos hpos]; field_simp [ne_of_gt hpos]; ring
      · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) hkj.symm
        have hneg : t j - t k < 0 := sub_neg.mpr (ht_strictMono hgt)
        rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg]; ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hcard_erase : (Finset.univ.erase j).card = d := by simp [Finset.card_erase_of_mem]
    have hprod_m1 : ∏ _k ∈ Finset.univ.erase j, (-1 : ℝ) = (-1 : ℝ) ^ d := by
      rw [Finset.prod_const, hcard_erase]
    have hprod_sgn :
        ∏ k ∈ Finset.univ.erase j, (if k < j then (1 : ℝ) else -1) = (-1 : ℝ) ^ (d - (j : ℕ)) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have hbij :
          ((Finset.univ.erase j).filter (fun k : Fin (d + 1) => ¬ k < j)) = Finset.Ioi j := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_Ioi]
        constructor
        · rintro ⟨hne', hnot⟩; exact lt_of_le_of_ne (not_lt.mp hnot) hne'.symm
        · intro hlt; exact ⟨ne_of_gt hlt, not_lt.mpr (le_of_lt hlt)⟩
      rw [hbij, Fin.card_Ioi]
      omega
    rw [hprod_m1, hprod_sgn]
    have hsign_eq : (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ d) = 1 := by
      have hj_le : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj_le, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← mul_assoc, hsign_eq, one_mul]
  have hP_rad_bound : ∀ T : ℝ, M < T → ∀ ζ : ℂ, ‖ζ‖ ≤ 2 * s * R →
      ‖P.eval ζ‖ ≤ T * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) := by
    intro T hT ζ hζ
    have hT_pos : 0 < T := lt_of_le_of_lt hM_nn hT
    have hconn := hConn d hd P hP.1 T hT
    have h0_in : (0 : ℂ) ∈ {z : ℂ | ‖P.eval z‖ < T} := by
      show ‖P.eval 0‖ < T; rw [hP.2.1, norm_zero]; exact hT_pos
    have hcR_in : cR ∈ {z : ℂ | ‖P.eval z‖ < T} := by
      show ‖P.eval cR‖ < T; exact lt_of_le_of_lt (hM_ge cR hcR_crit) hT
    have himg_conn : IsPreconnected ((fun z : ℂ => ‖z‖) '' {z : ℂ | ‖P.eval z‖ < T}) :=
      hconn.isPreconnected.image _ continuous_norm.continuousOn
    have h0_img : (0 : ℝ) ∈ (fun z : ℂ => ‖z‖) '' {z : ℂ | ‖P.eval z‖ < T} :=
      ⟨0, h0_in, norm_zero⟩
    have hR_img : R ∈ (fun z : ℂ => ‖z‖) '' {z : ℂ | ‖P.eval z‖ < T} :=
      ⟨cR, hcR_in, hR_eq.symm⟩
    have hex_w : ∀ j : Fin (d + 1), ∃ w ∈ {z : ℂ | ‖P.eval z‖ < T}, ‖w‖ = t j :=
      fun j => himg_conn.Icc_subset h0_img hR_img (ht_range j)
    choose w hw_in hw_norm using hex_w
    have hw_inj : Function.Injective w := by
      intro i j hij
      apply ht_strictMono.injective
      rw [← hw_norm i, ← hw_norm j, hij]
    have hlag := congr_arg (fun p : ℂ[X] => p.eval ζ)
      (lagrange_interpolation_deep P (le_of_eq hP.1) w hw_inj)
    rw [Polynomial.eval_finsetSum] at hlag
    set u : ℝ := 2 * s * R
    have hu_nn : 0 ≤ u := by positivity
    have hnorm_le :
        ‖P.eval ζ‖ ≤ T * ∑ j : Fin (d + 1), ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| := by
      rw [hlag, Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_prod]
      have hPj : ‖P.eval (w j)‖ ≤ T := le_of_lt (hw_in j)
      have hEach : ∀ k ∈ Finset.univ.erase j,
          ‖(C (w j - w k)⁻¹ * (X - C (w k))).eval ζ‖ ≤ (u + t k) / |t j - t k| := by
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hne_t : t j - t k ≠ 0 := sub_ne_zero.mpr (fun h => hkj (ht_strictMono.injective h.symm))
        have habs_pos : 0 < |t j - t k| := abs_pos.mpr hne_t
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          norm_mul, norm_inv]
        rw [inv_mul_eq_div]
        have hnum : ‖ζ - w k‖ ≤ u + t k := by
          calc
            ‖ζ - w k‖ ≤ ‖ζ‖ + ‖w k‖ := norm_sub_le _ _
            _ ≤ u + t k := by rw [hw_norm k]; linarith
        have hden : |t j - t k| ≤ ‖w j - w k‖ := by
          rw [← hw_norm j, ← hw_norm k]
          exact abs_norm_sub_norm_le (w j) (w k)
        have hw_pos : 0 < ‖w j - w k‖ := lt_of_lt_of_le habs_pos hden
        calc
          ‖ζ - w k‖ / ‖w j - w k‖ ≤ (u + t k) / ‖w j - w k‖ :=
            div_le_div_of_nonneg_right hnum (le_of_lt hw_pos)
          _ ≤ (u + t k) / |t j - t k| :=
            div_le_div_of_nonneg_left (by have := (ht_range k).1; linarith) habs_pos hden
      have hprod_le :
          ∏ k ∈ Finset.univ.erase j, ‖(C (w j - w k)⁻¹ * (X - C (w k))).eval ζ‖ ≤
            ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| := by
        have hprod_aux : ∀ (S : Finset (Fin (d + 1))) (f g : Fin (d + 1) → ℝ),
            (∀ k ∈ S, 0 ≤ f k) → (∀ k ∈ S, f k ≤ g k) → ∏ k ∈ S, f k ≤ ∏ k ∈ S, g k := by
          intro S f g hf hfg
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S' haS ih =>
            rw [Finset.prod_insert haS, Finset.prod_insert haS]
            have hfa := hf a (Finset.mem_insert_self a S')
            have hfga := hfg a (Finset.mem_insert_self a S')
            have hft : ∀ k ∈ S', 0 ≤ f k := fun k hk => hf k (Finset.mem_insert_of_mem hk)
            have hfgt : ∀ k ∈ S', f k ≤ g k := fun k hk => hfg k (Finset.mem_insert_of_mem hk)
            exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)
        exact hprod_aux (Finset.univ.erase j) _ _ (fun k _ => norm_nonneg _) hEach
      exact mul_le_mul hPj hprod_le (Finset.prod_nonneg (fun k _ => norm_nonneg _)) (le_of_lt hT_pos)
    rw [hcheb_lagrange u hu_nn] at hnorm_le
    have harg : 1 + 2 * u / R = 1 + 4 * s := by
      dsimp [u]; field_simp [ne_of_gt hR_pos]; ring
    rw [harg] at hnorm_le
    have hge1 : (1 : ℝ) ≤ 1 + 4 * s := by linarith
    have hcheb_eq : (chebPolyDeep d).eval (1 + 4 * s) = Real.cosh ((d : ℝ) * Real.arcosh (1 + 4 * s)) := by
      conv_lhs => rw [← Real.cosh_arcosh hge1]
      exact chebPolyDeep_eval_cosh d _
    have hcosh_le := prop_3_2_arcosh_and_chebyshev_bounds.2.2 d (1 + 4 * s) hge1
    rw [hcheb_eq] at hnorm_le
    exact le_trans hnorm_le (mul_le_mul_of_nonneg_left hcosh_le (le_of_lt hT_pos))
  -- Step 2: Cauchy derivative bound on ‖z‖ = s * R, then let T ↓ M
  set r : ℝ := s * R
  have hr_pos : 0 < r := mul_pos hs hR_pos
  set B : ℝ := (Xv / ((d : ℝ) * s)) * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hP'_bound : ∀ z : ℂ, ‖z‖ = r → ‖P.derivative.eval z‖ ≤ B := by
    intro z hz
    have hbound_T : ∀ T : ℝ, M < T →
        ‖P.derivative.eval z‖ ≤ T * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
      intro T hT
      set Qz : ℂ[X] := P.comp (X + C z)
      have hQz_deg : Qz.natDegree ≤ d := by
        dsimp [Qz]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hP.1]
      have hQz_deriv : Qz.derivative.eval 0 = P.derivative.eval z := by
        dsimp [Qz]
        rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
          Polynomial.derivative_C, add_zero, one_mul]
        simp
      rw [← hQz_deriv]
      apply poly_deriv_zero_le_div_radius_deep (by omega) Qz hQz_deg hr_pos
      intro ζ hζ
      dsimp [Qz]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      apply hP_rad_bound T hT (ζ + z)
      calc
        ‖ζ + z‖ ≤ ‖ζ‖ + ‖z‖ := norm_add_le _ _
        _ = 2 * s * R := by rw [hζ, hz]; dsimp [r]; ring
    have hbound_M :
        ‖P.derivative.eval z‖ ≤ M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
      by_contra hlt
      push Not at hlt
      set E : ℝ := Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r
      have hE_pos : 0 < E := by dsimp [E]; positivity
      set ε : ℝ := (‖P.derivative.eval z‖ - M * E) / (2 * E)
      have hε_pos : 0 < ε := by
        dsimp [ε]
        have : M * E = M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
          dsimp [E]; ring
        exact div_pos (by linarith) (by positivity)
      have h1 := hbound_T (M + ε) (by linarith)
      have h2 : (M + ε) * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r = (M + ε) * E := by
        dsimp [E]; ring
      rw [h2] at h1
      have h3 : (M + ε) * E = (‖P.derivative.eval z‖ + M * E) / 2 := by
        dsimp [ε]; field_simp [ne_of_gt hE_pos]; ring
      have h4 : M * E = M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
        dsimp [E]; ring
      linarith
    have hM_to_B : M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r ≤ B := by
      have hstep : M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r ≤
          (dualSmaleD0 P * R) * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hr_pos)
        exact mul_le_mul_of_nonneg_right hM_le_DR (le_of_lt (Real.exp_pos _))
      have heq : (dualSmaleD0 P * R) * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r = B := by
        dsimp [B, Xv, r]
        field_simp [ne_of_gt hR_pos, ne_of_gt hd_pos, ne_of_gt hs]
      linarith
    exact le_trans hbound_M hM_to_B
  -- Step 3: Apply polynomial Jensen inequality to P.derivative on ‖z‖ = r = s * R
  have hjensen := poly_jensen_le P.derivative hP.2.2 hr_pos hB_pos hP'_bound
  have hlogB : Real.log B = Real.log (Xv / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) := by
    dsimp [B]
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  rw [hlogB] at hjensen
  have hmap_eq :
      (criticalCopies P).map (fun c => logPos (s / (‖c‖ / R))) =
        P.derivative.roots.map (fun c => logPos (r / ‖c‖)) := by
    unfold criticalCopies
    apply Multiset.map_congr rfl
    intro c _
    congr 1
    dsimp [r]
    rw [div_div_eq_mul_div]
  rw [hmap_eq]
  exact ⟨hjensen, hsecond⟩

end DualSmale.Proofs
end
end
