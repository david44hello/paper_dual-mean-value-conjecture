/-
DualSmale — half-disc uniformization identity and finite Blaschke product boundary formulas.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.RatPos
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale
open scoped BigOperators Classical

/-- Exact pseudohyperbolic distance identity for the half-disc map `U(W) = 1 / W - W / T²`
    used in the proof of Theorem 1.3. -/
theorem thm_1_3_halfDiscU_sigma_identity (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let t := ratPosLowerT x
    let T := ratPosUpperT x
    let w := ratPosW x
    let Ut := (halfDiscU T (t : ℂ)).re
    let Uw := (halfDiscU T (w : ℂ)).re
    0 < Uw ∧ Uw < Ut ∧ (Ut - Uw) / (Ut + Uw) = ratPosSigma x := by
  dsimp only
  set t : ℝ := ratPosLowerT x
  set T : ℝ := ratPosUpperT x
  set w : ℝ := ratPosW x
  have hx2_pos : 0 < x ^ 2 := by positivity
  have hx2_lt_x : x ^ 2 < x := by nlinarith only [hx0, hx1]
  have hA_gt5 : 5 < ratPosA x := by unfold ratPosA; nlinarith only [hx0, hx1]
  have hs_pos : 0 < ratPosS x := by unfold ratPosS; linarith only [hA_gt5]
  have ht_pos : 0 < t := by dsimp only [t]; unfold ratPosLowerT ratPosS; linarith only [hA_gt5]
  have htw : t < w := by
    dsimp only [t, w]; unfold ratPosLowerT ratPosW
    have : ratPosS x < ratPosS x / x := by rw [lt_div_iff₀ hx0]; nlinarith only [hs_pos, hx1]
    linarith only [this]
  have hwT : w < T := by
    dsimp only [w, T]; unfold ratPosW ratPosUpperT
    have : ratPosS x / x < ratPosS x / x ^ 2 := by
      rw [div_lt_div_iff₀ hx0 hx2_pos]; nlinarith only [hs_pos, hx2_lt_x]
    linarith only [this]
  have hw_pos : 0 < w := lt_trans ht_pos htw
  have hT_pos : 0 < T := lt_trans hw_pos hwT
  have hre_ofReal : ∀ u : ℝ, (halfDiscU T (u : ℂ)).re = 1 / u - u / T ^ 2 := by
    intro u
    unfold halfDiscU
    have h1 : (1 : ℂ) / (u : ℂ) = (((1 / u : ℝ) : ℂ)) := by push_cast; rfl
    have h2 : (u : ℂ) / (T : ℂ) ^ 2 = (((u / T ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [hre_ofReal w, hre_ofReal t]
  have hUw_eq : 1 / w - w / T ^ 2 = (T ^ 2 - w ^ 2) / (w * T ^ 2) := by
    field_simp [ne_of_gt hw_pos, ne_of_gt hT_pos]
  have hUw_pos : 0 < 1 / w - w / T ^ 2 := by
    rw [hUw_eq]
    exact div_pos (by nlinarith only [hw_pos, hwT]) (by positivity)
  have hdiff_eq :
      (1 / t - t / T ^ 2) - (1 / w - w / T ^ 2) = (w - t) * (T ^ 2 + t * w) / (t * w * T ^ 2) := by
    field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos]
    ring
  have hUt_gt : 1 / w - w / T ^ 2 < 1 / t - t / T ^ 2 := by
    have hpos : 0 < (w - t) * (T ^ 2 + t * w) / (t * w * T ^ 2) :=
      div_pos (mul_pos (by linarith only [htw]) (by nlinarith only [ht_pos, hw_pos, hT_pos]))
        (by positivity)
    linarith only [hdiff_eq, hpos]
  have hsum_eq :
      (1 / t - t / T ^ 2) + (1 / w - w / T ^ 2) = (w + t) * (T ^ 2 - t * w) / (t * w * T ^ 2) := by
    field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos]
    ring
  have hquot :
      ((1 / t - t / T ^ 2) - (1 / w - w / T ^ 2)) /
        ((1 / t - t / T ^ 2) + (1 / w - w / T ^ 2)) = ratPosSigma x := by
    rw [hdiff_eq, hsum_eq]
    unfold ratPosSigma
    have hT2_tw : 0 < T ^ 2 - t * w := by nlinarith only [ht_pos, htw, hwT]
    have hwt_pos : 0 < w + t := by linarith only [ht_pos, hw_pos]
    change ((w - t) * (T ^ 2 + t * w) / (t * w * T ^ 2)) /
        ((w + t) * (T ^ 2 - t * w) / (t * w * T ^ 2)) =
      (w - t) / (w + t) * ((T ^ 2 + t * w) / (T ^ 2 - t * w))
    field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos, ne_of_gt hwt_pos,
      ne_of_gt hT2_tw]
  exact ⟨hUw_pos, hUt_gt, hquot⟩

/-- Monotonicity of `p ↦ 2 p / (1 + p²)` on `[0, 1]` used in Lemma 2.3. -/
theorem lemma_2_3_blaschke_monotone {p r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hle : 2 * p / (1 + p ^ 2) ≤ 2 * r / (1 + r ^ 2)) :
    p ≤ r := by
  have _ := hp0
  have _ := hr1
  have h1p : 0 < 1 + p ^ 2 := by positivity
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hcross : 2 * p * (1 + r ^ 2) ≤ 2 * r * (1 + p ^ 2) :=
    (div_le_div_iff₀ h1p h1r).mp hle
  have hfac : 0 ≤ 2 * (r - p) * (1 - p * r) := by nlinarith only [hcross]
  by_contra hlt
  push Not at hlt
  have hpr : p * r < 1 := by nlinarith only [hp0, hp1, hr0, hr1, hlt]
  nlinarith only [hfac, hlt, hpr]

/-- Elementary derivative of a single Blaschke factor `z ↦ (z - a) / (1 - star a * z)`. -/
private lemma hasDerivAt_blaschkeFactor (a ζ : ℂ) (ha : ‖a‖ < 1) (hζ : ‖ζ‖ = 1) :
    let f : ℂ → ℂ := fun z => (z - a) / (1 - star a * z)
    HasDerivAt f ((1 - star a * a) / (1 - star a * ζ) ^ 2) ζ ∧
    ‖f ζ‖ = 1 ∧
    f ζ ≠ 0 ∧
    ((1 - star a * a) / (1 - star a * ζ) ^ 2) / f ζ =
      ζ⁻¹ * (((1 - ‖a‖ ^ 2) / ‖ζ - a‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  have hden_ne : 1 - star a * ζ ≠ 0 := by
    intro h0
    have h1 : star a * ζ = 1 := by linear_combination -h0
    have hn := congr_arg norm h1
    rw [norm_mul, norm_star, hζ, mul_one, norm_one] at hn
    linarith
  have hnum_ne : ζ - a ≠ 0 := by
    intro h0
    have h1 : ζ = a := sub_eq_zero.mp h0
    rw [h1] at hζ
    linarith
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hζ
    norm_num at hζ
  have hζ_mul_star : ζ * star ζ = 1 := by
    have h1 := Complex.mul_conj ζ
    rw [Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one] at h1
    exact h1
  have hden_eq : 1 - star a * ζ = ζ * star (ζ - a) := by
    rw [star_sub, mul_sub, hζ_mul_star]
    ring
  have hnorm_den : ‖1 - star a * ζ‖ = ‖ζ - a‖ := by
    rw [hden_eq, norm_mul, hζ, one_mul, norm_star]
  have hf_norm : ‖(ζ - a) / (1 - star a * ζ)‖ = 1 := by
    rw [norm_div, hnorm_den, div_self (norm_ne_zero_iff.mpr hnum_ne)]
  have hf_ne : (ζ - a) / (1 - star a * ζ) ≠ 0 := div_ne_zero hnum_ne hden_ne
  have hderiv :
      HasDerivAt (fun z : ℂ => (z - a) / (1 - star a * z))
        ((1 - star a * a) / (1 - star a * ζ) ^ 2) ζ := by
    have h1 : HasDerivAt (fun z : ℂ => z - a) 1 ζ :=
      (hasDerivAt_id ζ).sub_const a
    have h2 : HasDerivAt (fun z : ℂ => 1 - star a * z) (-star a) ζ := by
      have hm : HasDerivAt (fun z : ℂ => star a * z) (star a) ζ := by
        simpa [mul_one] using (hasDerivAt_id ζ).const_mul (star a)
      exact HasDerivAt.const_sub (1 : ℂ) hm
    have hq := h1.div h2 hden_ne
    convert hq using 1
    ring
  have hlogderiv :
      ((1 - star a * a) / (1 - star a * ζ) ^ 2) / ((ζ - a) / (1 - star a * ζ)) =
        ζ⁻¹ * (((1 - ‖a‖ ^ 2) / ‖ζ - a‖ ^ 2 : ℝ) : ℂ) := by
    have ha_norm : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]
      have h1 := Complex.mul_conj a
      rw [Complex.normSq_eq_norm_sq] at h1
      exact h1
    have hza_norm : (ζ - a) * star (ζ - a) = ((‖ζ - a‖ ^ 2 : ℝ) : ℂ) := by
      have h1 := Complex.mul_conj (ζ - a)
      rw [Complex.normSq_eq_norm_sq] at h1
      exact h1
    have hza_ne : ((‖ζ - a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hnum_ne)
    have hprod_den : (ζ - a) * (1 - star a * ζ) = ζ * ((‖ζ - a‖ ^ 2 : ℝ) : ℂ) := by
      rw [hden_eq]
      calc
        (ζ - a) * (ζ * star (ζ - a)) = ζ * ((ζ - a) * star (ζ - a)) := by ring
        _ = ζ * ((‖ζ - a‖ ^ 2 : ℝ) : ℂ) := by rw [hza_norm]
    have hcast : (((1 - ‖a‖ ^ 2) / ‖ζ - a‖ ^ 2 : ℝ) : ℂ) =
        (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / ((‖ζ - a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hcast, ← ha_norm]
    calc
      ((1 - star a * a) / (1 - star a * ζ) ^ 2) / ((ζ - a) / (1 - star a * ζ))
          = (1 - star a * a) / ((ζ - a) * (1 - star a * ζ)) := by
            field_simp [hden_ne, hnum_ne]
      _ = (1 - star a * a) / (ζ * ((‖ζ - a‖ ^ 2 : ℝ) : ℂ)) := by rw [hprod_den]
      _ = ζ⁻¹ * ((1 - star a * a) / ((‖ζ - a‖ ^ 2 : ℝ) : ℂ)) := by
            field_simp [hζ_ne, hza_ne]
  exact ⟨hderiv, hf_norm, hf_ne, hlogderiv⟩

/-- Logarithmic derivative of a finite product of differentiable nonvanishing functions. -/
private lemma hasDerivAt_finset_prod_logderiv {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (f' : ι → ℂ) (ζ : ℂ)
    (hd : ∀ k ∈ S, HasDerivAt (f k) (f' k) ζ)
    (hne : ∀ k ∈ S, f k ζ ≠ 0) :
    HasDerivAt (fun z => ∏ k ∈ S, f k z)
      ((∏ k ∈ S, f k ζ) * ∑ k ∈ S, f' k / f k ζ) ζ := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const ζ (1 : ℂ)
  | @insert j s hjs ih =>
    have hdj : HasDerivAt (f j) (f' j) ζ := hd j (Finset.mem_insert_self j s)
    have hnej : f j ζ ≠ 0 := hne j (Finset.mem_insert_self j s)
    have hds : ∀ k ∈ s, HasDerivAt (f k) (f' k) ζ :=
      fun k hk => hd k (Finset.mem_insert_of_mem hk)
    have hnes : ∀ k ∈ s, f k ζ ≠ 0 :=
      fun k hk => hne k (Finset.mem_insert_of_mem hk)
    have ihs := ih hds hnes
    have hfun : (fun z => ∏ k ∈ insert j s, f k z) = fun z => f j z * ∏ k ∈ s, f k z := by
      ext z
      exact Finset.prod_insert hjs
    rw [hfun, Finset.prod_insert hjs, Finset.sum_insert hjs]
    have hmul := hdj.mul ihs
    convert hmul using 1
    field_simp [hnej]

/-- Finite Blaschke product unit-circle modulus and boundary derivative sum formula
    `|B'(ζ)| = ∑ (1 - |a_k|²) / |ζ - a_k|²` on `𝕋` from Lemma 2.3. -/
theorem lemma_2_3_blaschke_boundary_modulus_and_deriv {ι : Type*} (S : Finset ι)
    (lam : ℂ) (hlam : ‖lam‖ = 1) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    let B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
    ‖B ζ‖ = 1 ∧ ‖deriv B ζ‖ = ∑ k ∈ S, (1 - ‖a k‖ ^ 2) / ‖ζ - a k‖ ^ 2 := by
  dsimp only
  set f : ι → ℂ → ℂ := fun k z => (z - a k) / (1 - star (a k) * z)
  set f' : ι → ℂ := fun k => (1 - star (a k) * a k) / (1 - star (a k) * ζ) ^ 2
  have hfac : ∀ k ∈ S,
      HasDerivAt (f k) (f' k) ζ ∧
      ‖f k ζ‖ = 1 ∧
      f k ζ ≠ 0 ∧
      f' k / f k ζ = ζ⁻¹ * (((1 - ‖a k‖ ^ 2) / ‖ζ - a k‖ ^ 2 : ℝ) : ℂ) :=
    fun k hk => hasDerivAt_blaschkeFactor (a k) ζ (ha k hk) hζ
  have hBnorm : ‖lam * ∏ k ∈ S, f k ζ‖ = 1 := by
    rw [norm_mul, hlam, one_mul, norm_prod]
    exact Finset.prod_eq_one (fun k hk => (hfac k hk).2.1)
  have hPderiv : HasDerivAt (fun z => ∏ k ∈ S, f k z)
      ((∏ k ∈ S, f k ζ) * ∑ k ∈ S, f' k / f k ζ) ζ :=
    hasDerivAt_finset_prod_logderiv S f f' ζ
      (fun k hk => (hfac k hk).1) (fun k hk => (hfac k hk).2.2.1)
  have hBderiv : HasDerivAt (fun z => lam * ∏ k ∈ S, f k z)
      (lam * ((∏ k ∈ S, f k ζ) * ∑ k ∈ S, f' k / f k ζ)) ζ :=
    hPderiv.const_mul lam
  have hsum_eq :
      (∑ k ∈ S, f' k / f k ζ) =
        ζ⁻¹ * (((∑ k ∈ S, (1 - ‖a k‖ ^ 2) / ‖ζ - a k‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => (hfac k hk).2.2.2)
  have hsum_nonneg : 0 ≤ ∑ k ∈ S, (1 - ‖a k‖ ^ 2) / ‖ζ - a k‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro k hk
    have hak : ‖a k‖ < 1 := ha k hk
    have hnn : 0 ≤ ‖a k‖ := norm_nonneg _
    exact div_nonneg (by nlinarith only [hak, hnn]) (sq_nonneg _)
  have hderiv_norm :
      ‖deriv (fun z => lam * ∏ k ∈ S, f k z) ζ‖ = ∑ k ∈ S, (1 - ‖a k‖ ^ 2) / ‖ζ - a k‖ ^ 2 := by
    rw [hBderiv.deriv, ← mul_assoc, hsum_eq, norm_mul, hBnorm, one_mul, norm_mul, norm_inv, hζ,
      inv_one, one_mul, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
  exact ⟨hBnorm, hderiv_norm⟩

end DualSmale.Proofs
end
end
