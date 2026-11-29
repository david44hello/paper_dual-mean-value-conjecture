/-
DualSmale — Section 5 full bounded-spread strictness, Theorem 1.2 assembly & rigidity, and Section 6 deep cores.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.BoundedSpreadCore
public import DualSmale.Proofs.Section6Cores
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Part 1: Full Finite-Degree Proposition 5.1 Perturbation Strictness -/

private lemma hasDerivAt_ofReal_complex (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hconst : ∀ y : ℝ, y ≠ t → slope (fun x : ℝ => (x : ℂ)) t y = (1 : ℂ) := by
    intro y hy
    rw [slope_def_module, Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hy), Complex.ofReal_one]
  exact tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun y hy => (hconst y hy).symm)

private lemma hasDerivAt_finset_prod_complex {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → ℝ → ℂ) (a : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i a) a) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i a * ∏ k ∈ s.erase i, f k a) a := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const a (1 : ℂ)
  | @insert j t hjt ih =>
    have hj : HasDerivAt (f j) (f' j a) a := hf j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, HasDerivAt (f i) (f' i a) a :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod := hj.mul (ih ht)
    have hfun : (fun x => ∏ i ∈ insert j t, f i x) = fun x => f j x * ∏ i ∈ t, f i x := by
      ext x; exact Finset.prod_insert hjt
    rw [hfun]
    convert hprod using 1
    rw [Finset.sum_insert hjt, Finset.erase_insert hjt, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hij : j ≠ i := fun h => hjt (h ▸ hi)
    have herase : (insert j t).erase i = insert j (t.erase i) := Finset.erase_insert_of_ne hij
    have hj_not : j ∉ t.erase i := fun h => hjt (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hj_not]
    ring

private lemma norm_one_sub_mul_le_exp (t : ℝ) (w : ℂ) :
    ‖1 - (t : ℂ) * w‖ ≤ Real.exp (-t * w.re + t ^ 2 * ‖w‖ ^ 2 / 2) := by
  by_cases h0 : 1 - (t : ℂ) * w = 0
  · rw [h0, norm_zero]
    exact le_of_lt (Real.exp_pos _)
  · have hpos : 0 < ‖1 - (t : ℂ) * w‖ := norm_pos_iff.mpr h0
    have hlog := prop_5_1_log_factor_and_exact_J.1 t w h0
    calc
      ‖1 - (t : ℂ) * w‖ = Real.exp (Real.log ‖1 - (t : ℂ) * w‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (-t * w.re + t ^ 2 * ‖w‖ ^ 2 / 2) := Real.exp_le_exp.mpr hlog

private lemma integral_sq_mul_exp_neg_le {lam : ℝ} (hlam : 0 < lam) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in (0 : ℝ)..b, t ^ 2 * Real.exp (-(lam * t))) ≤ 2 / lam ^ 3 := by
  set F : ℝ → ℝ := fun t => -Real.exp (-(lam * t)) * (t ^ 2 / lam + 2 * t / lam ^ 2 + 2 / lam ^ 3)
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) b, HasDerivAt F (t ^ 2 * Real.exp (-(lam * t))) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => -(lam * x)) (-lam) t := by
      have h1 : HasDerivAt (fun x : ℝ => lam * x) lam t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul lam
      simpa using h1.fun_neg
    have hexp : HasDerivAt (fun x : ℝ => -Real.exp (-(lam * x)))
        (-(Real.exp (-(lam * t)) * (-lam))) t :=
      (hlin.exp).fun_neg
    have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 / lam + 2 * x / lam ^ 2 + 2 / lam ^ 3)
        (2 * t / lam + 2 / lam ^ 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / lam) (2 * t / lam) t := by
        simpa using (hasDerivAt_pow 2 t).div_const lam
      have h2 : HasDerivAt (fun x : ℝ => 2 * x / lam ^ 2) (2 / lam ^ 2) t := by
        have := ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const (lam ^ 2)
        simpa using this
      have h3 := (h1.fun_add h2).fun_add (hasDerivAt_const t (2 / lam ^ 3))
      simpa [add_zero] using h3
    have hm := hexp.mul hpoly
    convert hm using 1
    field_simp [ne_of_gt hlam]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 2 * Real.exp (-(lam * t)))
      MeasureTheory.volume 0 b := (by fun_prop : Continuous _).intervalIntegrable 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F]
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
  have hnonneg : 0 ≤ Real.exp (-(lam * b)) * (b ^ 2 / lam + 2 * b / lam ^ 2 + 2 / lam ^ 3) := by
    positivity
  linarith

private lemma exp_neg_le_div_pow4 {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 24 / x ^ 4 := by
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hx) 5
  have hmem : 4 ∈ Finset.range 5 := Finset.mem_range.mpr (by norm_num)
  have hterm : x ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) :=
    Finset.single_le_sum (f := fun m : ℕ => x ^ m / (m.factorial : ℝ)) (fun m _ => by positivity) hmem
  have hle : x ^ 4 / 24 ≤ Real.exp x := by
    have : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [← this]
    exact le_trans hterm hsum
  rw [Real.exp_neg]
  have hpos : 0 < x ^ 4 / 24 := by positivity
  have hinv := inv_anti₀ hpos hle
  simpa [inv_div] using hinv

private lemma exp_neg_le_div_pow2 {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 2 / x ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hx) 3
  have hmem : 2 ∈ Finset.range 3 := Finset.mem_range.mpr (by norm_num)
  have hterm : x ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) :=
    Finset.single_le_sum (f := fun m : ℕ => x ^ m / (m.factorial : ℝ)) (fun m _ => by positivity) hmem
  have hle : x ^ 2 / 2 ≤ Real.exp x := by
    have : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [← this]
    exact le_trans hterm hsum
  rw [Real.exp_neg]
  have hpos : 0 < x ^ 2 / 2 := by positivity
  have hinv := inv_anti₀ hpos hle
  simpa [inv_div] using hinv

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

private lemma norm_integral_sub_le_of_deriv {f f' : ℝ → ℂ} {B : ℝ}
    (hf : ∀ a ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' a) a)
    (hf'_cont : Continuous f')
    (hB : ∀ a ∈ Set.Icc (0 : ℝ) 1, ‖f' a‖ ≤ B) :
    ‖f 1 - f 0‖ ≤ B := by
  have hint : IntervalIntegrable f' MeasureTheory.volume 0 1 := hf'_cont.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hf hint]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := f') (C := B) (fun a ha => by
      have ha' : a ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ha
        exact ⟨le_of_lt ha.1, ha.2⟩
      exact hB a ha')
  simpa using h1

private lemma norm_integral_sub_le_of_second_deriv {f f' f'' : ℝ → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hf : ∀ a ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' a) a)
    (hf' : ∀ a ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f' (f'' a) a)
    (hf'_cont : Continuous f') (hf''_cont : Continuous f'')
    (hf'0 : f' 0 = 0)
    (hB : ∀ a ∈ Set.Icc (0 : ℝ) 1, ‖f'' a‖ ≤ B) :
    ‖f 1 - f 0‖ ≤ B := by
  have hf'_bound : ∀ a ∈ Set.Icc (0 : ℝ) 1, ‖f' a‖ ≤ B := by
    intro a ha
    have hint : IntervalIntegrable f'' MeasureTheory.volume 0 a := hf''_cont.intervalIntegrable 0 a
    have hftc : (∫ s in (0 : ℝ)..a, f'' s) = f' a - f' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hf' s (by
          rw [Set.uIcc_of_le ha.1] at hs
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact ⟨hs.1, le_trans hs.2 ha.2⟩)) hint
    rw [hf'0, sub_zero] at hftc
    rw [← hftc]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a)
      (f := f'') (C := B) (fun s hs => by
        rw [Set.uIoc_of_le ha.1] at hs
        exact hB s ⟨le_of_lt hs.1, le_trans hs.2 ha.2⟩)
    rw [sub_zero, abs_of_nonneg ha.1] at h1
    nlinarith [ha.2]
  exact norm_integral_sub_le_of_deriv hf hf'_cont hf'_bound

private lemma prop_5_1_interp_decay {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 1 ≤ M)
    (α : Fin n → ℂ) (β : ℂ) (v cdec : ℝ)
    (hα_mean : ((n : ℂ)⁻¹) * ∑ l : Fin n, α l = 1)
    (hα_bound : ∀ l : Fin n, ‖α l‖ ≤ M)
    (hv_eq : v = ((n : ℝ)⁻¹) * ∑ l : Fin n, ‖α l - 1‖ ^ 2)
    (hv_pos : 0 < v)
    (hβ_norm_le1 : ‖β‖ ≤ 1)
    (hβ_gap : 2 * cdec ≤ 2 * β.re - ‖β‖ ^ 2 * (1 + v)) :
    let δ : Fin n → ℂ := fun l => β * (α l - 1)
    let w : Fin n → ℝ → ℂ := fun l a => β + (a : ℂ) * δ l
    (∀ (a t : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ l : Fin n, ‖∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)‖ ≤
        Real.exp M * Real.exp (-(cdec * (n : ℝ) * t))) ∧
    (∀ (a t : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (l m : Fin n), m ≠ l →
        ‖∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a)‖ ≤
          Real.exp (2 * M) * Real.exp (-(cdec * (n : ℝ) * t))) := by
  dsimp only
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set δ : Fin n → ℂ := fun l => β * (α l - 1)
  set w : Fin n → ℝ → ℂ := fun l a => β + (a : ℂ) * δ l
  have hδ_sum : ∑ l : Fin n, δ l = 0 := by
    dsimp [δ]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hsum_α : ∑ l : Fin n, α l = (n : ℂ) := by
      have h1 := congr_arg (fun z : ℂ => (n : ℂ) * z) hα_mean
      rw [← mul_assoc, mul_inv_cancel₀ hnC_ne, one_mul, mul_one] at h1
      exact h1
    simp [hsum_α]
  have hδ_sq_sum : ∑ l : Fin n, ‖δ l‖ ^ 2 = ‖β‖ ^ 2 * ((n : ℝ) * v) := by
    dsimp [δ]
    rw [hv_eq]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
    field_simp [ne_of_gt hnR_pos]
  have hw_norm_le : ∀ (l : Fin n) (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → ‖w l a‖ ≤ M := by
    intro l a ha
    have hw_eq : w l a = β * (((1 - a : ℝ) : ℂ) * 1 + (a : ℂ) * α l) := by
      dsimp [w, δ]; push_cast; ring
    rw [hw_eq, norm_mul]
    have hconv : ‖((1 - a : ℝ) : ℂ) * 1 + (a : ℂ) * α l‖ ≤ M := by
      calc
        ‖((1 - a : ℝ) : ℂ) * 1 + (a : ℂ) * α l‖
            ≤ ‖((1 - a : ℝ) : ℂ) * 1‖ + ‖(a : ℂ) * α l‖ := norm_add_le _ _
        _ = (1 - a) + a * ‖α l‖ := by
            rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [ha.2]),
              norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1]
        _ ≤ (1 - a) * M + a * M := by
            have h1 : 1 - a ≤ (1 - a) * M := by nlinarith [ha.2, hM]
            have h2 : a * ‖α l‖ ≤ a * M := mul_le_mul_of_nonneg_left (hα_bound l) ha.1
            linarith
        _ = M := by ring
    calc
      ‖β‖ * ‖((1 - a : ℝ) : ℂ) * 1 + (a : ℂ) * α l‖ ≤ 1 * M :=
        mul_le_mul hβ_norm_le1 hconv (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hexp_total : ∀ (a t : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      ∑ l : Fin n, (-t * (w l a).re + t ^ 2 * ‖w l a‖ ^ 2 / 2) ≤ -(cdec * (n : ℝ) * t) := by
    intro a t ha ht
    have hsum_w_re : ∑ l : Fin n, (w l a).re = (n : ℝ) * β.re := by
      have hsum_w : ∑ l : Fin n, w l a = (n : ℂ) * β := by
        dsimp [w]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, hδ_sum, mul_zero, add_zero]
      have := congr_arg Complex.re hsum_w
      rw [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero] at this
      exact this
    have hsum_w_sq : ∑ l : Fin n, ‖w l a‖ ^ 2 ≤ (n : ℝ) * ‖β‖ ^ 2 * (1 + v) := by
      have hterm : ∀ l : Fin n, ‖w l a‖ ^ 2 =
          ‖β‖ ^ 2 + 2 * a * (β * star (δ l)).re + a ^ 2 * ‖δ l‖ ^ 2 := by
        intro l
        dsimp [w]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      have hcross0 : ∑ l : Fin n, (β * star (δ l)).re = 0 := by
        have hs : ∑ l : Fin n, β * star (δ l) = 0 := by
          rw [← Finset.mul_sum, ← star_sum, hδ_sum, star_zero, mul_zero]
        have := congr_arg Complex.re hs
        rw [Complex.re_sum, Complex.zero_re] at this
        exact this
      rw [hcross0, mul_zero, add_zero, hδ_sq_sum]
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
      have hnn : 0 ≤ ‖β‖ ^ 2 * ((n : ℝ) * v) := by positivity
      nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w_re]
    have hrew_sq : ∑ l : Fin n, t ^ 2 * ‖w l a‖ ^ 2 / 2 =
        (t ^ 2 / 2) * ∑ l : Fin n, ‖w l a‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [hrew_sq]
    have ht2_le : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    have hstep1 : (t ^ 2 / 2) * ∑ l : Fin n, ‖w l a‖ ^ 2 ≤
        (t / 2) * ((n : ℝ) * ‖β‖ ^ 2 * (1 + v)) := by
      calc
        (t ^ 2 / 2) * ∑ l : Fin n, ‖w l a‖ ^ 2
            ≤ (t ^ 2 / 2) * ((n : ℝ) * ‖β‖ ^ 2 * (1 + v)) :=
              mul_le_mul_of_nonneg_left hsum_w_sq (by positivity)
        _ ≤ (t / 2) * ((n : ℝ) * ‖β‖ ^ 2 * (1 + v)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hstep2 : -t * ((n : ℝ) * β.re) + (t / 2) * ((n : ℝ) * ‖β‖ ^ 2 * (1 + v)) =
        -((n : ℝ) * t * (2 * β.re - ‖β‖ ^ 2 * (1 + v)) / 2) := by ring
    have hnt_nn : 0 ≤ (n : ℝ) * t := mul_nonneg (le_of_lt hnR_pos) ht.1
    have hstep3 : cdec * (n : ℝ) * t ≤ (n : ℝ) * t * (2 * β.re - ‖β‖ ^ 2 * (1 + v)) / 2 := by
      nlinarith [hβ_gap, hnt_nn]
    linarith [hstep1, hstep2, hstep3]
  have hsingle : ∀ (a t : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ u : Fin n, -(-t * (w u a).re + t ^ 2 * ‖w u a‖ ^ 2 / 2) ≤ M := by
    intro a t ha ht u
    have hre : (w u a).re ≤ ‖w u a‖ := Complex.re_le_norm _
    have hwM : ‖w u a‖ ≤ M := hw_norm_le u a ha
    have htM : t * (w u a).re ≤ M := by
      calc
        t * (w u a).re ≤ t * ‖w u a‖ := mul_le_mul_of_nonneg_left hre ht.1
        _ ≤ 1 * M := mul_le_mul ht.2 hwM (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hsq : 0 ≤ t ^ 2 * ‖w u a‖ ^ 2 / 2 := by positivity
    linarith only [htM, hsq]
  constructor
  · intro a t ha ht l
    rw [norm_prod]
    calc
      ∏ k ∈ Finset.univ.erase l, ‖1 - (t : ℂ) * w k a‖
          ≤ ∏ k ∈ Finset.univ.erase l, Real.exp (-t * (w k a).re + t ^ 2 * ‖w k a‖ ^ 2 / 2) :=
            finset_prod_le_prod_nonneg (Finset.univ.erase l) _ _
              (fun k _ => norm_nonneg _) (fun k _ => norm_one_sub_mul_le_exp t (w k a))
      _ = Real.exp (∑ k ∈ Finset.univ.erase l, (-t * (w k a).re + t ^ 2 * ‖w k a‖ ^ 2 / 2)) :=
            (Real.exp_sum _ _).symm
      _ ≤ Real.exp (M + -(cdec * (n : ℝ) * t)) := by
            apply Real.exp_le_exp.mpr
            have hadd := Finset.add_sum_erase Finset.univ
              (fun k => -t * (w k a).re + t ^ 2 * ‖w k a‖ ^ 2 / 2) (Finset.mem_univ l)
            have htot := hexp_total a t ha ht
            have h1 := hsingle a t ha ht l
            linarith only [hadd, htot, h1]
      _ = Real.exp M * Real.exp (-(cdec * (n : ℝ) * t)) := Real.exp_add _ _
  · intro a t ha ht l m hml
    rw [norm_prod]
    calc
      ∏ k ∈ (Finset.univ.erase l).erase m, ‖1 - (t : ℂ) * w k a‖
          ≤ ∏ k ∈ (Finset.univ.erase l).erase m,
              Real.exp (-t * (w k a).re + t ^ 2 * ‖w k a‖ ^ 2 / 2) :=
            finset_prod_le_prod_nonneg ((Finset.univ.erase l).erase m) _ _
              (fun k _ => norm_nonneg _) (fun k _ => norm_one_sub_mul_le_exp t (w k a))
      _ = Real.exp (∑ k ∈ (Finset.univ.erase l).erase m,
            (-t * (w k a).re + t ^ 2 * ‖w k a‖ ^ 2 / 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * M + -(cdec * (n : ℝ) * t)) := by
            apply Real.exp_le_exp.mpr
            have hadd1 := Finset.add_sum_erase Finset.univ
              (fun k => -t * (w k a).re + t ^ 2 * ‖w k a‖ ^ 2 / 2) (Finset.mem_univ l)
            have hm_mem : m ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hml, Finset.mem_univ m⟩
            have hadd2 := Finset.add_sum_erase (Finset.univ.erase l)
              (fun k => -t * (w k a).re + t ^ 2 * ‖w k a‖ ^ 2 / 2) hm_mem
            have htot := hexp_total a t ha ht
            have h1l := hsingle a t ha ht l
            have h1m := hsingle a t ha ht m
            linarith only [hadd1, hadd2, htot, h1l, h1m]
      _ = Real.exp (2 * M) * Real.exp (-(cdec * (n : ℝ) * t)) := Real.exp_add _ _

private lemma prop_5_1_interp_integral_diff {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 1 ≤ M)
    (α : Fin n → ℂ) (β : ℂ) (v cdec : ℝ)
    (hα_mean : ((n : ℂ)⁻¹) * ∑ l : Fin n, α l = 1)
    (hα_bound : ∀ l : Fin n, ‖α l‖ ≤ M)
    (hv_eq : v = ((n : ℝ)⁻¹) * ∑ l : Fin n, ‖α l - 1‖ ^ 2)
    (hv_pos : 0 < v)
    (hβ_norm_le1 : ‖β‖ ≤ 1)
    (hcdec_pos : 0 < cdec)
    (hβ_gap : 2 * cdec ≤ 2 * β.re - ‖β‖ ^ 2 * (1 + v)) :
    ‖(∫ t in (0 : ℝ)..1, ∏ l : Fin n, (1 - (t : ℂ) * (β * α l))) -
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ n)‖ ≤
      ((8 / 3) * Real.exp M / cdec ^ 3 + Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) *
        (v / (n : ℝ) ^ 2) := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set δ : Fin n → ℂ := fun l => β * (α l - 1)
  set w : Fin n → ℝ → ℂ := fun l a => β + (a : ℂ) * δ l
  set Q : ℝ → ℝ → ℂ := fun a t => ∏ l : Fin n, (1 - (t : ℂ) * w l a)
  obtain ⟨hprod_omit1, hprod_omit2⟩ :=
    prop_5_1_interp_decay hn hM α β v cdec hα_mean hα_bound hv_eq hv_pos hβ_norm_le1 hβ_gap
  have hδ_sum : ∑ l : Fin n, δ l = 0 := by
    dsimp [δ]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hsum_α : ∑ l : Fin n, α l = (n : ℂ) := by
      have h1 := congr_arg (fun z : ℂ => (n : ℂ) * z) hα_mean
      rw [← mul_assoc, mul_inv_cancel₀ hnC_ne, one_mul, mul_one] at h1
      exact h1
    simp [hsum_α]
  have hδ_sq_le : ∑ l : Fin n, ‖δ l‖ ^ 2 ≤ (n : ℝ) * v := by
    have hδ_sq_sum : ∑ l : Fin n, ‖δ l‖ ^ 2 = ‖β‖ ^ 2 * ((n : ℝ) * v) := by
      dsimp [δ]
      rw [hv_eq]
      simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
      field_simp [ne_of_gt hnR_pos]
    rw [hδ_sq_sum]
    have hβ2 : ‖β‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg β]
    nlinarith [mul_nonneg (le_of_lt hnR_pos) (le_of_lt hv_pos)]
  have hQ_deriv1 : ∀ (t a : ℝ),
      HasDerivAt (fun x => Q x t)
        (-(t : ℂ) * ∑ l : Fin n, δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)) a := by
    intro t a
    have hfac : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun x : ℝ => 1 - (t : ℂ) * w l x) (-(t : ℂ) * δ l) a := by
      intro l _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * δ l) (δ l) a := by
        simpa [one_mul] using (hasDerivAt_ofReal_complex a).mul_const (δ l)
      have h2 : HasDerivAt (fun x : ℝ => w l x) (δ l) a := by
        dsimp [w]; simpa [zero_add] using (hasDerivAt_const a β).fun_add h1
      have h4 := HasDerivAt.const_sub (1 : ℂ) (h2.const_mul (t : ℂ))
      convert h4 using 1
      ring
    have hp := hasDerivAt_finset_prod_complex Finset.univ
      (fun l x => 1 - (t : ℂ) * w l x) (fun l _ => -(t : ℂ) * δ l) a hfac
    have hderiv_eq : (∑ l : Fin n, (-(t : ℂ) * δ l) * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)) =
        -(t : ℂ) * ∑ l : Fin n, δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => mul_assoc (-(t : ℂ)) (δ l) _)
    exact hderiv_eq ▸ hp
  have hw_cont : ∀ l : Fin n, Continuous (w l) := fun l => by
    dsimp [w]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hdiff_small : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      ‖Q 1 t - Q 0 t‖ ≤ (4 / 3) * Real.exp M * ((n : ℝ) * v) * (t ^ 2 * Real.exp (-(cdec * (n : ℝ) * t))) := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have h1mtβ : (3 / 4 : ℝ) ≤ ‖1 - (t : ℂ) * β‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖(t : ℂ) * β‖ ≤ ‖1 - (t : ℂ) * β‖ := norm_sub_norm_le 1 ((t : ℂ) * β)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
      nlinarith [ht.1, ht.2, hβ_norm_le1]
    have h1mtβ_ne : 1 - (t : ℂ) * β ≠ 0 := norm_pos_iff.mp (by linarith)
    set Q' : ℝ → ℂ := fun a =>
      -(t : ℂ) * ∑ l : Fin n, δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)
    have hQ'_cont : Continuous Q' :=
      continuous_const.mul (continuous_finsetSum _ fun l _ =>
        continuous_const.mul (continuous_finsetProd _ fun k _ =>
          continuous_const.sub (continuous_const.mul (hw_cont k))))
    apply norm_integral_sub_le_of_deriv (fun a _ => hQ_deriv1 t a) hQ'_cont
    intro a ha
    have hid : Q' a = -((a : ℂ) * (t : ℂ) ^ 2 / (1 - (t : ℂ) * β)) *
        ∑ l : Fin n, (δ l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a) := by
      have h0 : ∑ l : Fin n, δ l * Q a t = 0 := by
        rw [← Finset.sum_mul, hδ_sum, zero_mul]
      have hsplit : ∑ l : Fin n, δ l * Q a t =
          (1 - (t : ℂ) * β) * (∑ l : Fin n, δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)) -
          (a : ℂ) * (t : ℂ) * (∑ l : Fin n, (δ l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        have hQl : Q a t = (1 - (t : ℂ) * w l a) * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a) := by
          dsimp [Q]
          exact (Finset.mul_prod_erase Finset.univ (fun k => 1 - (t : ℂ) * w k a) (Finset.mem_univ l)).symm
        rw [hQl]
        dsimp [w]
        ring
      rw [hsplit] at h0
      have hsum_eq :
          (1 - (t : ℂ) * β) * (∑ l : Fin n, δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)) =
          (a : ℂ) * (t : ℂ) * (∑ l : Fin n, (δ l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)) :=
        sub_eq_zero.mp h0
      dsimp [Q']
      have hmul := congr_arg (fun z : ℂ => -(t : ℂ) * (1 - (t : ℂ) * β)⁻¹ * z) hsum_eq
      have hL : -(t : ℂ) * (1 - (t : ℂ) * β)⁻¹ *
          ((1 - (t : ℂ) * β) * ∑ l : Fin n, δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)) =
          -(t : ℂ) * ∑ l : Fin n, δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a) := by
        field_simp [h1mtβ_ne]
      rw [hL] at hmul
      rw [hmul]
      field_simp [h1mtβ_ne]
    change ‖Q' a‖ ≤ _
    rw [hid, norm_mul, norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha.1, Real.norm_of_nonneg ht.1]
    have hcoeff : a * t ^ 2 / ‖1 - (t : ℂ) * β‖ ≤ (4 / 3) * t ^ 2 := by
      have ha1 : a * t ^ 2 ≤ t ^ 2 := by nlinarith [ha.2, sq_nonneg t]
      calc
        a * t ^ 2 / ‖1 - (t : ℂ) * β‖ ≤ t ^ 2 / ‖1 - (t : ℂ) * β‖ :=
          div_le_div_of_nonneg_right ha1 (by linarith)
        _ ≤ t ^ 2 / (3 / 4) := div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) h1mtβ
        _ = (4 / 3) * t ^ 2 := by ring
    have hsum_le :
        ‖∑ l : Fin n, (δ l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)‖ ≤
          Real.exp M * Real.exp (-(cdec * (n : ℝ) * t)) * ((n : ℝ) * v) := by
      calc
        ‖∑ l : Fin n, (δ l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)‖
            ≤ ∑ l : Fin n, ‖(δ l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ l : Fin n, ‖δ l‖ ^ 2 * (Real.exp M * Real.exp (-(cdec * (n : ℝ) * t))) := by
              apply Finset.sum_le_sum
              intro l _
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (hprod_omit1 a t ha ht01 l) (sq_nonneg _)
        _ = (∑ l : Fin n, ‖δ l‖ ^ 2) * (Real.exp M * Real.exp (-(cdec * (n : ℝ) * t))) := by
              rw [← Finset.sum_mul]
        _ ≤ ((n : ℝ) * v) * (Real.exp M * Real.exp (-(cdec * (n : ℝ) * t))) :=
              mul_le_mul_of_nonneg_right hδ_sq_le (by positivity)
        _ = Real.exp M * Real.exp (-(cdec * (n : ℝ) * t)) * ((n : ℝ) * v) := by ring
    calc
      a * t ^ 2 / ‖1 - (t : ℂ) * β‖ *
          ‖∑ l : Fin n, (δ l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)‖
          ≤ ((4 / 3) * t ^ 2) * (Real.exp M * Real.exp (-(cdec * (n : ℝ) * t)) * ((n : ℝ) * v)) :=
            mul_le_mul hcoeff hsum_le (norm_nonneg _) (by positivity)
      _ = (4 / 3) * Real.exp M * ((n : ℝ) * v) * (t ^ 2 * Real.exp (-(cdec * (n : ℝ) * t))) := by ring
  have hdiff_large : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1,
      ‖Q 1 t - Q 0 t‖ ≤ Real.exp (2 * M) * (n : ℝ) ^ 2 * v * Real.exp (-(cdec * (n : ℝ) / 4)) := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    set Q' : ℝ → ℂ := fun a =>
      -(t : ℂ) * ∑ l : Fin n, δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k a)
    set Q'' : ℝ → ℂ := fun a =>
      (t : ℂ) ^ 2 * ∑ l : Fin n, δ l *
        ∑ m ∈ Finset.univ.erase l, δ m * ∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a)
    have hQ'_cont : Continuous Q' :=
      continuous_const.mul (continuous_finsetSum _ fun l _ =>
        continuous_const.mul (continuous_finsetProd _ fun k _ =>
          continuous_const.sub (continuous_const.mul (hw_cont k))))
    have hQ''_cont : Continuous Q'' :=
      continuous_const.mul (continuous_finsetSum _ fun l _ =>
        continuous_const.mul (continuous_finsetSum _ fun m _ =>
          continuous_const.mul (continuous_finsetProd _ fun k _ =>
            continuous_const.sub (continuous_const.mul (hw_cont k)))))
    have hQ'0 : Q' 0 = 0 := by
      dsimp [Q', w]
      have hterm : ∀ l : Fin n,
          δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * (β + (0 : ℂ) * δ k)) =
            δ l * (1 - (t : ℂ) * β) ^ (n - 1) := by
        intro l
        simp only [zero_mul, add_zero, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
          Finset.card_univ, Fintype.card_fin]
      simp_rw [hterm, ← Finset.sum_mul, hδ_sum, zero_mul, mul_zero]
    have hQ_deriv2 : ∀ a ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Q' (Q'' a) a := by
      intro a _
      have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun x => δ l * ∏ k ∈ Finset.univ.erase l, (1 - (t : ℂ) * w k x))
            (δ l * (-(t : ℂ) * ∑ m ∈ Finset.univ.erase l,
              δ m * ∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a))) a := by
        intro l _
        have hfac : ∀ k ∈ Finset.univ.erase l,
            HasDerivAt (fun x : ℝ => 1 - (t : ℂ) * w k x) (-(t : ℂ) * δ k) a := by
          intro k _
          have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * δ k) (δ k) a := by
            simpa [one_mul] using (hasDerivAt_ofReal_complex a).mul_const (δ k)
          have h2 : HasDerivAt (fun x : ℝ => w k x) (δ k) a := by
            dsimp [w]; simpa [zero_add] using (hasDerivAt_const a β).fun_add h1
          have h4 := HasDerivAt.const_sub (1 : ℂ) (h2.const_mul (t : ℂ))
          convert h4 using 1
          ring
        have hp := hasDerivAt_finset_prod_complex (Finset.univ.erase l)
          (fun k x => 1 - (t : ℂ) * w k x) (fun k _ => -(t : ℂ) * δ k) a hfac
        have hm := hp.const_mul (δ l)
        have hderiv_eq :
            δ l * (∑ m ∈ Finset.univ.erase l,
              (-(t : ℂ) * δ m) * ∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a)) =
            δ l * (-(t : ℂ) * ∑ m ∈ Finset.univ.erase l,
              δ m * ∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a)) := by
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m _ => mul_assoc (-(t : ℂ)) (δ m) _)
        exact hderiv_eq ▸ hm
      have hsum := (HasDerivAt.fun_sum hterm).const_mul (-(t : ℂ))
      convert hsum using 1
      dsimp [Q'']
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _; ring
    apply norm_integral_sub_le_of_second_deriv (by positivity)
      (fun a _ => hQ_deriv1 t a) hQ_deriv2 hQ'_cont hQ''_cont hQ'0
    intro a ha
    have hcs : (∑ l : Fin n, ‖δ l‖) ^ 2 ≤ (n : ℝ) * ∑ l : Fin n, ‖δ l‖ ^ 2 := by
      have hnn : 0 ≤ ∑ l : Fin n, ∑ m : Fin n, (‖δ l‖ - ‖δ m‖) ^ 2 :=
        Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun m _ => sq_nonneg _))
      have hexp : ∑ l : Fin n, ∑ m : Fin n, (‖δ l‖ - ‖δ m‖) ^ 2 =
          2 * (n : ℝ) * (∑ l : Fin n, ‖δ l‖ ^ 2) - 2 * (∑ l : Fin n, ‖δ l‖) ^ 2 := by
        have h1 : ∀ l : Fin n, ∑ m : Fin n, (‖δ l‖ - ‖δ m‖) ^ 2 =
            (n : ℝ) * ‖δ l‖ ^ 2 - 2 * (‖δ l‖ * (∑ m : Fin n, ‖δ m‖)) + (∑ m : Fin n, ‖δ m‖ ^ 2) := by
          intro l
          have hr : ∀ m : Fin n, (‖δ l‖ - ‖δ m‖) ^ 2 =
              ‖δ l‖ ^ 2 - (2 * ‖δ l‖) * ‖δ m‖ + ‖δ m‖ ^ 2 := fun m => by ring
          simp_rw [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith only [hnn, hexp]
    have hcs_v : (∑ l : Fin n, ‖δ l‖) ^ 2 ≤ (n : ℝ) ^ 2 * v := by
      calc
        (∑ l : Fin n, ‖δ l‖) ^ 2 ≤ (n : ℝ) * ∑ l : Fin n, ‖δ l‖ ^ 2 := hcs
        _ ≤ (n : ℝ) * ((n : ℝ) * v) := mul_le_mul_of_nonneg_left hδ_sq_le (le_of_lt hnR_pos)
        _ = (n : ℝ) ^ 2 * v := by ring
    dsimp [Q'']
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht01.1]
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith [ht01.1, ht01.2]
    have hexp_le : Real.exp (-(cdec * (n : ℝ) * t)) ≤ Real.exp (-(cdec * (n : ℝ) / 4)) := by
      apply Real.exp_le_exp.mpr
      have hcn : 0 ≤ cdec * (n : ℝ) := by positivity
      have : cdec * (n : ℝ) / 4 ≤ cdec * (n : ℝ) * t := by nlinarith [ht.1, hcn]
      linarith
    have hsum_le :
        ‖∑ l : Fin n, δ l * ∑ m ∈ Finset.univ.erase l,
            δ m * ∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a)‖ ≤
          Real.exp (2 * M) * Real.exp (-(cdec * (n : ℝ) / 4)) * (∑ l : Fin n, ‖δ l‖) ^ 2 := by
      calc
        ‖∑ l : Fin n, δ l * ∑ m ∈ Finset.univ.erase l,
            δ m * ∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a)‖
            ≤ ∑ l : Fin n, ‖δ l * ∑ m ∈ Finset.univ.erase l,
                δ m * ∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a)‖ := norm_sum_le _ _
        _ ≤ ∑ l : Fin n, ‖δ l‖ * ∑ m ∈ Finset.univ.erase l,
              ‖δ m‖ * (Real.exp (2 * M) * Real.exp (-(cdec * (n : ℝ) / 4))) := by
              apply Finset.sum_le_sum
              intro l _
              rw [norm_mul]
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
              intro m hm
              have hml : m ≠ l := (Finset.mem_erase.mp hm).1
              rw [norm_mul]
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              exact le_trans (hprod_omit2 a t ha ht01 l m hml)
                (mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _)))
        _ ≤ ∑ l : Fin n, ‖δ l‖ * ∑ m : Fin n,
              ‖δ m‖ * (Real.exp (2 * M) * Real.exp (-(cdec * (n : ℝ) / 4))) := by
              apply Finset.sum_le_sum
              intro l _
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Finset.univ)
                (fun m _ _ => by positivity)
        _ = Real.exp (2 * M) * Real.exp (-(cdec * (n : ℝ) / 4)) * (∑ l : Fin n, ‖δ l‖) ^ 2 := by
              simp_rw [← Finset.sum_mul]
              ring
    calc
      t ^ 2 * ‖∑ l : Fin n, δ l * ∑ m ∈ Finset.univ.erase l,
          δ m * ∏ k ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w k a)‖
          ≤ 1 * (Real.exp (2 * M) * Real.exp (-(cdec * (n : ℝ) / 4)) * ((n : ℝ) ^ 2 * v)) := by
            apply mul_le_mul ht2_le1 _ (norm_nonneg _) zero_le_one
            exact le_trans hsum_le (mul_le_mul_of_nonneg_left hcs_v (by positivity))
      _ = Real.exp (2 * M) * (n : ℝ) ^ 2 * v * Real.exp (-(cdec * (n : ℝ) / 4)) := by ring
  have hQ1_eq : ∀ t : ℝ, Q 1 t = ∏ l : Fin n, (1 - (t : ℂ) * (β * α l)) := by
    intro t
    dsimp [Q, w, δ]
    apply Finset.prod_congr rfl; intro l _; ring
  have hQ0_eq : ∀ t : ℝ, Q 0 t = (1 - (t : ℂ) * β) ^ n := by
    intro t
    dsimp [Q, w]
    simp only [zero_mul, add_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hQ_cont : ∀ a : ℝ, Continuous (Q a) := fun a =>
    continuous_finsetProd _ fun l _ =>
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hint_Q1 : IntervalIntegrable (fun t => Q 1 t) MeasureTheory.volume 0 1 :=
    (hQ_cont 1).intervalIntegrable 0 1
  have hint_Q0 : IntervalIntegrable (fun t => Q 0 t) MeasureTheory.volume 0 1 :=
    (hQ_cont 0).intervalIntegrable 0 1
  have hIJ_eq : (∫ t in (0 : ℝ)..1, ∏ l : Fin n, (1 - (t : ℂ) * (β * α l))) -
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ n) =
      (∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t)) +
      (∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t)) := by
    simp_rw [← hQ1_eq, ← hQ0_eq]
    rw [← intervalIntegral.integral_sub hint_Q1 hint_Q0]
    have hcont : Continuous (fun t => Q 1 t - Q 0 t) := (hQ_cont 1).sub (hQ_cont 0)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 4)) (hcont.intervalIntegrable (1 / 4) 1)).symm
  have hpart1 : ‖∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t)‖ ≤
      ((8 / 3) * Real.exp M / cdec ^ 3) * (v / (n : ℝ) ^ 2) := by
    set C1 : ℝ := (4 / 3) * Real.exp M * ((n : ℝ) * v)
    have hcont_l : Continuous (fun t => ‖Q 1 t - Q 0 t‖) := ((hQ_cont 1).sub (hQ_cont 0)).norm
    have hcont_r : Continuous (fun t => C1 * (t ^ 2 * Real.exp (-(cdec * (n : ℝ) * t)))) := by
      fun_prop
    have hle_int :
        ‖∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t)‖ ≤
          ∫ t in (0 : ℝ)..(1 / 4), C1 * (t ^ 2 * Real.exp (-(cdec * (n : ℝ) * t))) := by
      calc
        ‖∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t)‖
            ≤ ∫ t in (0 : ℝ)..(1 / 4), ‖Q 1 t - Q 0 t‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..(1 / 4), C1 * (t ^ 2 * Real.exp (-(cdec * (n : ℝ) * t))) :=
              intervalIntegral.integral_mono_on (by norm_num)
                (hcont_l.intervalIntegrable 0 (1 / 4)) (hcont_r.intervalIntegrable 0 (1 / 4))
                hdiff_small
    rw [intervalIntegral.integral_const_mul] at hle_int
    have hexp_int := integral_sq_mul_exp_neg_le (mul_pos hcdec_pos hnR_pos) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hmul : C1 * (∫ t in (0 : ℝ)..(1 / 4), t ^ 2 * Real.exp (-(cdec * (n : ℝ) * t))) ≤
        C1 * (2 / (cdec * (n : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_left hexp_int (by dsimp [C1]; positivity)
    have hrew : C1 * (2 / (cdec * (n : ℝ)) ^ 3) =
        ((8 / 3) * Real.exp M / cdec ^ 3) * (v / (n : ℝ) ^ 2) := by
      dsimp [C1]
      field_simp [ne_of_gt hcdec_pos, ne_of_gt hnR_pos]
      ring
    linarith only [hle_int, hmul, hrew]
  have hpart2 : ‖∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t)‖ ≤
      (Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) * (v / (n : ℝ) ^ 2) := by
    set B2 : ℝ := Real.exp (2 * M) * (n : ℝ) ^ 2 * v * Real.exp (-(cdec * (n : ℝ) / 4))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 4 : ℝ)) (b := 1)
      (f := fun t => Q 1 t - Q 0 t) (C := B2) (fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
        exact hdiff_large t ⟨le_of_lt ht.1, ht.2⟩)
    have h2 : B2 * |1 - (1 / 4 : ℝ)| ≤ B2 := by
      have hB2_nn : 0 ≤ B2 := by dsimp [B2]; positivity
      have habs : |1 - (1 / 4 : ℝ)| = 3 / 4 := by norm_num
      rw [habs]; linarith only [hB2_nn]
    have hexp4 := exp_neg_le_div_pow4 (by positivity : 0 < cdec * (n : ℝ) / 4)
    have h3 : B2 ≤ (Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) * (v / (n : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hexp4 (by positivity : 0 ≤ Real.exp (2 * M) * (n : ℝ) ^ 2 * v)
      have hrew : Real.exp (2 * M) * (n : ℝ) ^ 2 * v * (24 / (cdec * (n : ℝ) / 4) ^ 4) =
          (Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) * (v / (n : ℝ) ^ 2) := by
        field_simp [ne_of_gt hcdec_pos, ne_of_gt hnR_pos]
        ring
      dsimp [B2]
      linarith only [hmul, hrew]
    exact le_trans h1 (le_trans h2 h3)
  rw [hIJ_eq]
  have htri := norm_add_le (∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t))
    (∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t))
  linarith only [htri, hpart1, hpart2]

/-- Full finite-degree Proposition 5.1 (`prop:bounded-spread`) perturbation strictness:
    for every `M ≥ 1`, there exist `v₀ > 0` and `d₀ ≥ 2` such that every normalized polynomial `P`
    of degree `d ≥ d₀` whose mean-normalized reciprocal critical points `α_l` satisfy `|α_l| ≤ M`
    and `0 < v = n⁻¹ ∑ |α_l - 1|² ≤ v₀` strictly satisfies `d * D(P) > 1`. -/
theorem prop_5_1_finite_degree_strictness (M : ℝ) (hM : 1 ≤ M) :
    ∃ (v₀ : ℝ) (d₀ : ℕ), 0 < v₀ ∧ 2 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (P : ℂ[X]), IsNormalized d P →
        ∀ (c : Fin (d - 1) → ℂ),
          ((List.ofFn c : List ℂ) : Multiset ℂ) = criticalCopies P →
          let μ₁ : ℂ := (((d - 1 : ℕ) : ℂ)⁻¹) * ∑ l : Fin (d - 1), (c l)⁻¹
          μ₁ ≠ 0 →
          let α : Fin (d - 1) → ℂ := fun l => (c l)⁻¹ / μ₁
          let v : ℝ := (((d - 1 : ℕ) : ℝ)⁻¹) * ∑ l : Fin (d - 1), ‖α l - 1‖ ^ 2
          (∀ l, ‖α l‖ ≤ M) → 0 < v → v ≤ v₀ →
          1 < (d : ℝ) * dualSmaleD0 P := by
  set cM : ℝ := 1 / (4 * (M + 1) ^ 2 + M + 2)
  have hcM_pos : 0 < cM := by dsimp [cM]; positivity
  set cdec : ℝ := 1 / (8 * M ^ 2)
  have hcdec_pos : 0 < cdec := by dsimp [cdec]; positivity
  set K1 : ℝ := (16 / 3) * Real.exp M / cdec ^ 3
  set K2 : ℝ := 2 * Real.exp (2 * M) * (24 * 256 / cdec ^ 4)
  set K3 : ℝ := 256 * M ^ 5
  set d₀ : ℕ := max 6 (Nat.ceil ((2 * (K1 + K2 + K3)) / cM) + 2)
  refine ⟨1 / 4, d₀, by norm_num, by omega, ?_⟩
  intro d hd P hP c hc_eq μ₁ hμ₁ α v hα_bound hv_pos hv_le
  let n : ℕ := d - 1
  have hd_ge6 : 6 ≤ d := le_trans (le_max_left _ _) hd
  have hn_pos : 1 ≤ n := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Mean of α is 1
  have hα_mean : ((n : ℂ)⁻¹) * ∑ l : Fin n, α l = 1 := by
    dsimp [α, μ₁]
    rw [← Finset.sum_div, mul_div_assoc']
    exact div_self hμ₁
  -- Extremal reciprocal gain
  obtain ⟨j, hj_re, hj_norm⟩ := prop_5_1_extremal_reciprocal_gain hn_pos hM α hα_mean hα_bound
  have hj_norm_ge1 : 1 ≤ ‖α j‖ := by
    have : 0 ≤ v / (4 * (M + 1) ^ 2 + M + 2) := by positivity
    linarith
  have hαj_ne0 : α j ≠ 0 := norm_pos_iff.mp (by linarith)
  have hαj_leM : ‖α j‖ ≤ M := hα_bound j
  -- Critical points are nonzero
  have hP'_ne : P.derivative ≠ 0 := derivative_ne_zero_of_natDegree (by omega) hP.1
  have hc_crit : ∀ l : Fin n, c l ∈ criticalPoints P := by
    intro l
    have hmem : c l ∈ criticalCopies P := by
      rw [← hc_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨l, rfl⟩)
    exact (Polynomial.mem_roots hP'_ne).mp hmem
  have hc_ne0 : ∀ l : Fin n, c l ≠ 0 := by
    intro l h0
    have hr : P.derivative.eval (c l) = 0 := hc_crit l
    rw [h0, hP.2.2] at hr
    exact one_ne_zero hr
  -- Factorization of P'
  have hP'_fac : ∀ z : ℂ, P.derivative.eval z = ∏ l : Fin n, (1 - z / c l) := by
    have hsp : P.derivative.Splits := IsAlgClosed.splits P.derivative
    have hprod_eval : ∀ z : ℂ, P.derivative.eval z = P.derivative.leadingCoeff * ∏ l : Fin n, (z - c l) := by
      intro z
      have hf := congr_arg (fun p : ℂ[X] => p.eval z) hsp.eq_prod_roots
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hf
      have hroots : P.derivative.roots = ((List.ofFn c : List ℂ) : Multiset ℂ) := hc_eq.symm
      rw [hroots] at hf
      have hmap : (((List.ofFn c : List ℂ) : Multiset ℂ).map (fun r => X - C r)).map
          (fun p => p.eval z) = ((List.ofFn (fun l : Fin n => z - c l) : List ℂ) : Multiset ℂ) := by
        rw [Multiset.map_map, Multiset.map_coe, List.map_ofFn]
        congr 1
        ext l
        simp
        rfl
      rw [hmap, Multiset.prod_coe, List.prod_ofFn] at hf
      exact hf
    have h0 := hprod_eval 0
    rw [hP.2.2] at h0
    simp only [zero_sub] at h0
    have hden_ne : (∏ l : Fin n, (-c l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun l _ => neg_ne_zero.mpr (hc_ne0 l))
    have hlead : P.derivative.leadingCoeff = (∏ l : Fin n, (-c l))⁻¹ := by
      have := congr_arg (fun w : ℂ => w * (∏ l : Fin n, (-c l))⁻¹) h0
      simp only [one_mul, mul_assoc, mul_inv_cancel₀ hden_ne, mul_one] at this
      exact this.symm
    intro z
    rw [hprod_eval z, hlead, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro l _
    field_simp [hc_ne0 l]
    ring
  -- Secant integral I = P(c j) / c j = ∫₀¹ ∏ l, (1 - t * β * α l) dt
  set β : ℂ := (α j)⁻¹
  have hβ_ne0 : β ≠ 0 := inv_ne_zero hαj_ne0
  have hβ_norm_le1 : ‖β‖ ≤ 1 := by
    dsimp [β]; rw [norm_inv]
    exact inv_le_one_of_one_le₀ hj_norm_ge1
  have hcj_div : ∀ l : Fin n, c j / c l = β * α l := by
    intro l
    dsimp [β, α]
    field_simp [hc_ne0 j, hc_ne0 l, hμ₁]
  set I : ℂ := ∫ t in (0 : ℝ)..1, ∏ l : Fin n, (1 - (t : ℂ) * (β * α l))
  have hI_eq : P.eval (c j) / c j = I := by
    set F : ℝ → ℂ := fun t => P.eval ((t : ℂ) * c j) / c j
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (∏ l : Fin n, (1 - (t : ℂ) * (β * α l))) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * c j) (c j) t := by
        simpa [one_mul] using (hasDerivAt_ofReal_complex t).mul_const (c j)
      have hPcomp : HasDerivAt (fun x : ℝ => P.eval ((x : ℂ) * c j))
          (P.derivative.eval ((t : ℂ) * c j) * c j) t := by
        have hPev : HasDerivAt (fun z : ℂ => P.eval z)
            (P.derivative.eval ((t : ℂ) * c j)) ((t : ℂ) * c j) := P.hasDerivAt ((t : ℂ) * c j)
        exact hPev.comp t hlin
      have hdiv := hPcomp.div_const (c j)
      convert hdiv using 1
      rw [mul_div_cancel_right₀ _ (hc_ne0 j), hP'_fac]
      apply Finset.prod_congr rfl
      intro l _
      rw [mul_div_assoc, hcj_div l]
    have hint : IntervalIntegrable (fun t : ℝ => ∏ l : Fin n, (1 - (t : ℂ) * (β * α l)))
        MeasureTheory.volume 0 1 :=
      (continuous_finsetProd _ fun l _ =>
        continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
    dsimp [F] at hftc
    simp only [one_mul, zero_mul, hP.2.1, zero_div, sub_zero] at hftc
    exact hftc.symm
  -- Exact comparison integral J = (1 - (1 - β)^d) / (d * β)
  set J : ℂ := ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ n
  have hJ_eq : J = (1 - (1 - β) ^ d) / ((d : ℂ) * β) := by
    have := prop_5_1_log_factor_and_exact_J.2 d (by omega) β hβ_ne0
    simpa [J, n] using this
  -- Decay gap for β
  have hβ_re_eq : β.re = (α j).re / ‖α j‖ ^ 2 := by
    dsimp [β]
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hβ_gap : 2 * cdec ≤ 2 * β.re - ‖β‖ ^ 2 * (1 + v) := by
    rw [hβ_re_eq]
    have hβ2 : ‖β‖ ^ 2 = 1 / ‖α j‖ ^ 2 := by dsimp [β]; rw [norm_inv, inv_pow, one_div]
    rw [hβ2]
    have hrew : 2 * ((α j).re / ‖α j‖ ^ 2) - 1 / ‖α j‖ ^ 2 * (1 + v) =
        (2 * (α j).re - 1 - v) / ‖α j‖ ^ 2 := by ring
    rw [hrew]
    have hnum : 1 / 4 ≤ 2 * (α j).re - 1 - v := by linarith
    have hden_pos : 0 < ‖α j‖ ^ 2 := by positivity
    have hden_le : ‖α j‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (α j)]
    calc
      2 * cdec = (1 / 4) / M ^ 2 := by dsimp [cdec]; ring
      _ ≤ (1 / 4) / ‖α j‖ ^ 2 := div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
      _ ≤ (2 * (α j).re - 1 - v) / ‖α j‖ ^ 2 := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
  -- Interpolation bound on ‖I - J‖
  have hsum_le : ‖I - J‖ ≤
      ((8 / 3) * Real.exp M / cdec ^ 3 + Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) *
        (v / (n : ℝ) ^ 2) :=
    prop_5_1_interp_integral_diff hn_pos hM α β v cdec hα_mean hα_bound rfl hv_pos
      hβ_norm_le1 hcdec_pos hβ_gap
  have hd_le_2n : (d : ℝ) ≤ 2 * (n : ℝ) := by
    have : d ≤ 2 * n := by omega
    exact_mod_cast this
  have hd_IJ : (d : ℝ) * ‖I - J‖ ≤ ((K1 + K2) / (n : ℝ)) * v := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hd_pos)
    have hcoeff : (d : ℝ) * ((8 / 3) * Real.exp M / cdec ^ 3 +
        Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) * (v / (n : ℝ) ^ 2) ≤
        ((K1 + K2) / (n : ℝ)) * v := by
      have hpos_sum : 0 ≤ (8 / 3) * Real.exp M / cdec ^ 3 +
          Real.exp (2 * M) * (24 * 256 / cdec ^ 4) := by positivity
      have hstep : (d : ℝ) * ((8 / 3) * Real.exp M / cdec ^ 3 +
          Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) * (v / (n : ℝ) ^ 2) ≤
          (2 * (n : ℝ)) * ((8 / 3) * Real.exp M / cdec ^ 3 +
          Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) * (v / (n : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hd_le_2n hpos_sum
      have heq : (2 * (n : ℝ)) * ((8 / 3) * Real.exp M / cdec ^ 3 +
          Real.exp (2 * M) * (24 * 256 / cdec ^ 4)) * (v / (n : ℝ) ^ 2) =
          ((K1 + K2) / (n : ℝ)) * v := by
        dsimp [K1, K2]
        field_simp [ne_of_gt hnR_pos, ne_of_gt hcdec_pos]
        ring
      linarith only [hstep, heq]
    linarith only [hmul, hcoeff]
  -- Bound ‖α j‖ * ‖1 - β‖^d ≤ (K3 / n) * v
  have htail_β : ‖α j‖ * ‖1 - β‖ ^ d ≤ (K3 / (n : ℝ)) * v := by
    have h1mβ_eq : 1 - β = (α j - 1) / α j := by
      dsimp [β]; field_simp [hαj_ne0]
    have hsq_le_nv : ‖1 - β‖ ^ 2 ≤ (n : ℝ) * v := by
      rw [h1mβ_eq, norm_div, div_pow]
      have hden1 : 1 ≤ ‖α j‖ ^ 2 := by nlinarith
      have hdiv : ‖α j - 1‖ ^ 2 / ‖α j‖ ^ 2 ≤ ‖α j - 1‖ ^ 2 :=
        div_le_self (sq_nonneg _) hden1
      have hsingle : ‖α j - 1‖ ^ 2 ≤ ∑ l : Fin n, ‖α l - 1‖ ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin n => ‖α l - 1‖ ^ 2) (fun l _ => sq_nonneg _)
          (Finset.mem_univ j)
      have hnv : ∑ l : Fin n, ‖α l - 1‖ ^ 2 = (n : ℝ) * v := by
        dsimp [v, n]
        have hdn_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := hnR_pos.ne'
        field_simp [hdn_ne]
      linarith
    have hsq_le_exp : ‖1 - β‖ ^ 2 ≤ Real.exp (-(1 / (2 * M ^ 2))) := by
      have hsq_id : ‖1 - β‖ ^ 2 = 1 - (2 * (α j).re - 1) / ‖α j‖ ^ 2 := by
        rw [h1mβ_eq, norm_div, div_pow]
        have hnum : ‖α j - 1‖ ^ 2 = ‖α j‖ ^ 2 - 2 * (α j).re + 1 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, sub_zero]
          ring
        rw [hnum]
        have hα2 : ‖α j‖ ^ 2 ≠ 0 := by positivity
        field_simp [hα2]
        ring
      have hgap : 1 / (2 * M ^ 2) ≤ (2 * (α j).re - 1) / ‖α j‖ ^ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ 2 * (α j).re - 1 := by linarith
        have hden_pos : 0 < ‖α j‖ ^ 2 := by positivity
        have hden_le : ‖α j‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (α j)]
        calc
          1 / (2 * M ^ 2) = (1 / 2) / M ^ 2 := by ring
          _ ≤ (1 / 2) / ‖α j‖ ^ 2 := div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
          _ ≤ (2 * (α j).re - 1) / ‖α j‖ ^ 2 := div_le_div_of_nonneg_right h1 (le_of_lt hden_pos)
      have hexp1 : 1 - 1 / (2 * M ^ 2) ≤ Real.exp (-(1 / (2 * M ^ 2))) := by
        have := Real.add_one_le_exp (-(1 / (2 * M ^ 2)))
        linarith
      linarith
    have hnorm_le1 : ‖1 - β‖ ≤ 1 := by
      have h1 : ‖1 - β‖ ^ 2 ≤ 1 :=
        le_trans hsq_le_exp (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      nlinarith [norm_nonneg (1 - β)]
    set m : ℕ := (d - 2) / 2
    have hm_pos : 1 ≤ m := by omega
    have hm_le : 2 * m ≤ d - 2 := Nat.mul_div_le (d - 2) 2
    have hpow_split : ‖1 - β‖ ^ d ≤ ‖1 - β‖ ^ 2 * (‖1 - β‖ ^ 2) ^ m := by
      have hd_eq : d = 2 + (d - 2) := by omega
      conv_lhs => rw [hd_eq, pow_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) hnorm_le1 hm_le
    have hpow_exp : (‖1 - β‖ ^ 2) ^ m ≤ Real.exp (-((m : ℝ) / (2 * M ^ 2))) := by
      calc
        (‖1 - β‖ ^ 2) ^ m ≤ (Real.exp (-(1 / (2 * M ^ 2)))) ^ m :=
          pow_le_pow_left₀ (sq_nonneg _) hsq_le_exp m
        _ = Real.exp ((m : ℝ) * (-(1 / (2 * M ^ 2)))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp (-((m : ℝ) / (2 * M ^ 2))) := by congr 1; ring
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp2 := exp_neg_le_div_pow2 (by positivity : 0 < (m : ℝ) / (2 * M ^ 2))
    have hm_ge : (n : ℝ) / 4 ≤ (m : ℝ) := by
      have : n ≤ 4 * m := by omega
      have hR : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast this
      linarith
    have hbound_m : Real.exp (-((m : ℝ) / (2 * M ^ 2))) ≤ 128 * M ^ 4 / (n : ℝ) ^ 2 := by
      have hM_ne : M ≠ 0 := by positivity
      have h1 : 2 / ((m : ℝ) / (2 * M ^ 2)) ^ 2 = 8 * M ^ 4 / (m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hmR_pos, hM_ne]; ring
      have h2 : 8 * M ^ 4 / (m : ℝ) ^ 2 ≤ 8 * M ^ 4 / ((n : ℝ) / 4) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hm_ge 2)
      have h3 : 8 * M ^ 4 / ((n : ℝ) / 4) ^ 2 = 128 * M ^ 4 / (n : ℝ) ^ 2 := by
        field_simp [ne_of_gt hnR_pos]; ring
      linarith
    have hpow_le : ‖1 - β‖ ^ d ≤ ((n : ℝ) * v) * (128 * M ^ 4 / (n : ℝ) ^ 2) := by
      calc
        ‖1 - β‖ ^ d ≤ ‖1 - β‖ ^ 2 * (‖1 - β‖ ^ 2) ^ m := hpow_split
        _ ≤ ((n : ℝ) * v) * Real.exp (-((m : ℝ) / (2 * M ^ 2))) :=
          mul_le_mul hsq_le_nv hpow_exp (pow_nonneg (sq_nonneg _) _) (by positivity)
        _ ≤ ((n : ℝ) * v) * (128 * M ^ 4 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hbound_m (by positivity)
    calc
      ‖α j‖ * ‖1 - β‖ ^ d ≤ M * (((n : ℝ) * v) * (128 * M ^ 4 / (n : ℝ) ^ 2)) :=
        mul_le_mul hαj_leM hpow_le (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (128 * M ^ 5 / (n : ℝ)) * v := by field_simp [ne_of_gt hnR_pos]
      _ ≤ (K3 / (n : ℝ)) * v := by
        dsimp [K3]
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hv_pos)
        apply div_le_div_of_nonneg_right _ (le_of_lt hnR_pos)
        have : 0 ≤ M ^ 5 := by positivity
        linarith
  -- Lower bound d * ‖J‖ and d * ‖I‖
  have hd_J : ‖α j‖ - ‖α j‖ * ‖1 - β‖ ^ d ≤ (d : ℝ) * ‖J‖ := by
    have hdJ_eq : (d : ℂ) * J = α j * (1 - (1 - β) ^ d) := by
      rw [hJ_eq]
      dsimp [β]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hdC, hαj_ne0]
    have hnorm : (d : ℝ) * ‖J‖ = ‖α j‖ * ‖1 - (1 - β) ^ d‖ := by
      have := congr_arg norm hdJ_eq
      rwa [norm_mul, Complex.norm_natCast, norm_mul] at this
    rw [hnorm]
    have htri : 1 - ‖1 - β‖ ^ d ≤ ‖1 - (1 - β) ^ d‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((1 - β) ^ d)
      rwa [norm_one, norm_pow] at this
    have hmul := mul_le_mul_of_nonneg_left htri (norm_nonneg (α j))
    linarith
  have hd_I : (d : ℝ) * ‖J‖ - (d : ℝ) * ‖I - J‖ ≤ (d : ℝ) * ‖I‖ := by
    have htri : ‖J‖ - ‖I - J‖ ≤ ‖I‖ := by
      have := norm_sub_le (J - I) (-I)
      have h1 : ‖J‖ - ‖I‖ ≤ ‖J - I‖ := norm_sub_norm_le J I
      rw [norm_sub_rev] at h1
      linarith
    nlinarith [hd_pos]
  -- Compare with d * dualSmaleD0 P
  have ha0 : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
  obtain ⟨_, _, _, _, hD_ge⟩ := dualSmaleD_attained d (by omega) P hP.1 0 ha0
  have hI_le_D : ‖I‖ ≤ dualSmaleD0 P := by
    rw [← hI_eq]
    have hsec : secantRatio P 0 (c j) = ‖P.eval (c j) / c j‖ := by
      unfold secantRatio
      rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one]
    rw [← hsec]
    exact hD_ge (c j) (hc_crit j)
  -- Final numerical check: (K1 + K2 + K3) / n < cM
  have hn_large : (2 * (K1 + K2 + K3)) / cM < (n : ℝ) := by
    have hceil : (2 * (K1 + K2 + K3)) / cM ≤ (Nat.ceil ((2 * (K1 + K2 + K3)) / cM) : ℝ) :=
      Nat.le_ceil _
    have hnat : Nat.ceil ((2 * (K1 + K2 + K3)) / cM) + 1 ≤ n := by
      have : Nat.ceil ((2 * (K1 + K2 + K3)) / cM) + 2 ≤ d := le_trans (le_max_right _ _) hd
      omega
    have hcast : (Nat.ceil ((2 * (K1 + K2 + K3)) / cM) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have herr_lt : (K1 + K2 + K3) / (n : ℝ) < cM := by
    rw [div_lt_iff₀ hnR_pos]
    have h1 := (div_lt_iff₀ hcM_pos).mp hn_large
    have hK_nn : 0 ≤ K1 + K2 + K3 := by dsimp [K1, K2, K3]; positivity
    linarith
  have hj_gain : 1 + cM * v ≤ ‖α j‖ := by
    have hv_n : ((n : ℝ)⁻¹) * ∑ l : Fin n, ‖α l - 1‖ ^ 2 = v := rfl
    rw [hv_n] at hj_norm
    have hrew : cM * v = v / (4 * (M + 1) ^ 2 + M + 2) := by dsimp [cM]; ring
    linarith only [hj_norm, hrew]
  have hcomb : 1 + (cM - (K1 + K2 + K3) / (n : ℝ)) * v ≤ (d : ℝ) * ‖I‖ := by
    have h1 : (K1 + K2) / (n : ℝ) * v + K3 / (n : ℝ) * v = (K1 + K2 + K3) / (n : ℝ) * v := by ring
    linarith [hj_gain, htail_β, hd_IJ, hd_J, hd_I]
  have hstrict : 1 < (d : ℝ) * ‖I‖ := by
    have hpos : 0 < (cM - (K1 + K2 + K3) / (n : ℝ)) * v := mul_pos (by linarith) hv_pos
    linarith
  exact lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left hI_le_D (le_of_lt hd_pos))

/-! ### Part 2: Theorem 1.2 Assembly & Unit-Circle Angular Rigidity -/

/-- Theorem 1.2 Part 1 assembly: combining the shifted-power upper bound `d * D_min(d) ≤ 1`
    with `liminf d * D_min(d) ≥ 1` gives `lim_{d → ∞} d * D_min(d) = 1`. -/
theorem thm_1_2_asymptotic_constant_of_liminf
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, 1 - ε ≤ (d : ℝ) * Dmin d) :
    Tendsto (fun d : ℕ => (d : ℝ) * Dmin d) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlow := hlower (ε / 2) (half_pos hε)
  have hge2 : ∀ᶠ d : ℕ in atTop, 2 ≤ d := Filter.eventually_ge_atTop 2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlow.and hge2)
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨hl, hd2⟩ := hN d hd
  have hup : (d : ℝ) * Dmin d ≤ 1 := (shiftedPower_witness_and_Dmin_le d hd2).2.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Theorem 1.2(b) Step 1 unit-circle angular rigidity: any normalized positive linear functional
    on `𝕋` with `|∫_𝕋 u⁻¹ dσ(u)| ≥ 1` has `|∫_𝕋 u⁻¹ dσ(u)| = 1` and concentrates at a single
    point `u₀ ∈ 𝕋` (`∫_𝕋 |u - u₀|² dσ(u) = 0`). -/
theorem thm_1_2_angular_rigidity_unit_circle
    (Λ : (ℂ → ℝ) → ℝ)
    (hadd : ∀ f g, Λ (fun u => f u + g u) = Λ f + Λ g)
    (hsmul : ∀ (r : ℝ) f, Λ (fun u => r * f u) = r * Λ f)
    (hmono : ∀ f, (∀ u : ℂ, ‖u‖ = 1 → 0 ≤ f u) → 0 ≤ Λ f)
    (hone : Λ (fun _ => 1) = 1)
    (hge : 1 ≤ ‖(⟨Λ (fun u => (u⁻¹).re), Λ (fun u => (u⁻¹).im)⟩ : ℂ)‖) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧ Λ (fun u => ‖u - u₀‖ ^ 2) = 0 := by
  set z : ℂ := ⟨Λ (fun u => (u⁻¹).re), Λ (fun u => (u⁻¹).im)⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hge
  set u₀ : ℂ := star z / (‖z‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz_pos),
      div_self (ne_of_gt hz_pos)]
  have hcongr : ∀ f₁ f₂ : ℂ → ℝ, (∀ u : ℂ, ‖u‖ = 1 → f₁ u = f₂ u) → Λ f₁ = Λ f₂ := by
    intro f₁ f₂ heq
    have hsub : ∀ a b : ℂ → ℝ, Λ (fun u => a u + (-1 : ℝ) * b u) = Λ a - Λ b := by
      intro a b; rw [hadd, hsmul]; ring
    have h1 : 0 ≤ Λ f₁ - Λ f₂ := by
      rw [← hsub]
      apply hmono
      intro u hu; rw [heq u hu]; ring_nf; exact le_rfl
    have h2 : 0 ≤ Λ f₂ - Λ f₁ := by
      rw [← hsub]
      apply hmono
      intro u hu; rw [heq u hu]; ring_nf; exact le_rfl
    linarith
  set g : ℂ → ℝ := fun u =>
    2 * (1 : ℝ) + (-(2 / ‖z‖)) * (z.re * (u⁻¹).re + z.im * (u⁻¹).im)
  have heq_on : ∀ u : ℂ, ‖u‖ = 1 → ‖u - u₀‖ ^ 2 = g u := by
    intro u hu
    have hu_inv : u⁻¹ = star u := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu, one_pow, inv_one,
        Complex.ofReal_one, mul_one, Complex.star_def]
    have hre_inv : (u⁻¹).re = u.re := by rw [hu_inv, Complex.star_def, Complex.conj_re]
    have him_inv : (u⁻¹).im = -u.im := by rw [hu_inv, Complex.star_def, Complex.conj_im]
    have hu₀_re : u₀.re = z.re / ‖z‖ := by
      dsimp [u₀]
      rw [Complex.div_ofReal_re, Complex.conj_re]
    have hu₀_im : u₀.im = -z.im / ‖z‖ := by
      dsimp [u₀]
      rw [Complex.div_ofReal_im, Complex.conj_im]
    have hsq : ‖u - u₀‖ ^ 2 = ‖u‖ ^ 2 + ‖u₀‖ ^ 2 - 2 * (u.re * u₀.re + u.im * u₀.im) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    rw [hsq, hu, hu₀_norm, hu₀_re, hu₀_im]
    dsimp [g]
    rw [hre_inv, him_inv]
    field_simp [ne_of_gt hz_pos]
    ring
  have hΛg : Λ g = 2 - 2 * ‖z‖ := by
    dsimp [g]
    rw [hadd, hsmul, hone, hsmul, hadd, hsmul, hsmul]
    have hz_sq : z.re * Λ (fun u => (u⁻¹).re) + z.im * Λ (fun u => (u⁻¹).im) = ‖z‖ ^ 2 := by
      have h1 : Λ (fun u => (u⁻¹).re) = z.re := rfl
      have h2 : Λ (fun u => (u⁻¹).im) = z.im := rfl
      rw [h1, h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hz_sq]
    field_simp [ne_of_gt hz_pos]
    ring
  refine ⟨u₀, hu₀_norm, ?_⟩
  have hnn : 0 ≤ Λ (fun u => ‖u - u₀‖ ^ 2) := hmono _ (fun u _ => sq_nonneg _)
  have hle : Λ (fun u => ‖u - u₀‖ ^ 2) ≤ 0 := by
    rw [hcongr _ g heq_on, hΛg]
    linarith
  linarith

/-! ### Part 3: Section 6 Inner Real-Part Gain, Beta Series & Eta Vanishing -/

/-- Proposition 6.1 inner-population real-part gain (`eq:inner-real-gain`):
    combining the small-site logarithmic lower bound with `Re γ_j < 3/4` on nonsmall inner sites. -/
theorem prop_6_1_inner_real_gain_algebra (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (a c r v : ℝ) (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) (hv : v ≤ 1 / 2)
    (x : Fin k → ℂ) (hx_r : ∀ i, r ≤ ‖x i‖)
    (small : Finset (Fin k))
    (hsmall_le : ∀ i ∈ small, ‖x i‖ ≤ a)
    (hnonsmall_gt : ∀ j ∉ small, a < ‖x j‖)
    (hsmall_log : ∀ i ∈ small,
      Real.log (c * (N : ℝ) * ‖x i‖) -
        ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
        (N : ℝ) * ‖x i‖ ^ 2 * ((1 + v) / 2 - (x i)⁻¹.re))
    (hnonsmall_re : ∀ j ∉ small, (x j)⁻¹.re < 3 / 4) :
    let V : ℝ := ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2
    (k : ℝ) / 4 + (V / (N : ℝ)) * (Real.log (c * (N : ℝ) * r) - (k : ℝ)) ≤
      (k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re := by
  have _ := hk
  have _ := ha
  dsimp only
  set V : ℝ := ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : ∀ i : Fin k, 0 < ‖x i‖ := fun i => lt_of_lt_of_le hr (hx_r i)
  -- Per-site inequality on small sites
  have hsmall_term : ∀ i ∈ small,
      1 / 4 + (‖(x i)⁻¹‖ ^ 2 / (N : ℝ)) *
        (Real.log (c * (N : ℝ) * r) - ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖)) ≤
      1 - (x i)⁻¹.re := by
    intro i hi
    have hlog_mono : Real.log (c * (N : ℝ) * r) ≤ Real.log (c * (N : ℝ) * ‖x i‖) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (hx_r i) (by positivity))
    have hden_pos : 0 < (N : ℝ) * ‖x i‖ ^ 2 := mul_pos hNR_pos (pow_pos (hx_pos i) 2)
    have hdiv : (Real.log (c * (N : ℝ) * r) - ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖)) /
        ((N : ℝ) * ‖x i‖ ^ 2) ≤ (1 + v) / 2 - (x i)⁻¹.re := by
      rw [div_le_iff₀ hden_pos]
      have h1 := hsmall_log i hi
      linarith
    have hrew : (Real.log (c * (N : ℝ) * r) - ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖)) /
        ((N : ℝ) * ‖x i‖ ^ 2) =
        (‖(x i)⁻¹‖ ^ 2 / (N : ℝ)) *
          (Real.log (c * (N : ℝ) * r) - ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖)) := by
      rw [norm_inv, inv_pow]
      field_simp [ne_of_gt hNR_pos, ne_of_gt (hx_pos i)]
    rw [hrew] at hdiv
    linarith
  -- Double sum bound: ∑_{i ∈ small} ‖(x i)⁻¹‖² ∑_{l ≠ i} log(1 + ‖x i‖ / ‖x l‖) ≤ k * V
  set nonsmall : Finset (Fin k) := Finset.univ \ small
  have hcard_split : (small.card : ℝ) + (nonsmall.card : ℝ) = (k : ℝ) := by
    have hnat : small.card + nonsmall.card = k := by
      dsimp [nonsmall]
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ small)
      simpa using h1.symm.trans (by omega) |> Eq.symm |> fun _ => by
        rw [add_comm]
        simpa using h1
    exact_mod_cast hnat
  have hdouble_le :
      ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2 * ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
        (k : ℝ) * V := by
    have hsplit_inner : ∀ i ∈ small,
        ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
          (∑ l ∈ small, ‖x i‖ / ‖x l‖) + (nonsmall.card : ℝ) := by
      intro i hi
      have hsub : Finset.univ.erase i ⊆ small ∪ nonsmall := by
        intro l _
        by_cases hl : l ∈ small
        · exact Finset.mem_union_left _ hl
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hl⟩)
      have hdisj : Disjoint small nonsmall := Finset.disjoint_sdiff
      have h1 : ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
          ∑ l ∈ small ∪ nonsmall, Real.log (1 + ‖x i‖ / ‖x l‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ =>
          Real.log_nonneg (by linarith [div_nonneg (norm_nonneg (x i)) (norm_nonneg (x l))]))
      rw [Finset.sum_union hdisj] at h1
      have hpart_s : ∑ l ∈ small, Real.log (1 + ‖x i‖ / ‖x l‖) ≤ ∑ l ∈ small, ‖x i‖ / ‖x l‖ := by
        apply Finset.sum_le_sum
        intro l _
        have hpos : 0 < 1 + ‖x i‖ / ‖x l‖ := by positivity
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hpart_ns : ∑ l ∈ nonsmall, Real.log (1 + ‖x i‖ / ‖x l‖) ≤ (nonsmall.card : ℝ) := by
        have hlog2 : Real.log 2 ≤ 1 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h := Real.log_le_log (by norm_num) h2e
          rwa [Real.log_exp] at h
        calc
          ∑ l ∈ nonsmall, Real.log (1 + ‖x i‖ / ‖x l‖) ≤ ∑ _l ∈ nonsmall, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro l hl
            have hl_ns : l ∉ small := (Finset.mem_sdiff.mp hl).2
            have hlt : ‖x i‖ < ‖x l‖ := lt_of_le_of_lt (hsmall_le i hi) (hnonsmall_gt l hl_ns)
            have hrat : ‖x i‖ / ‖x l‖ ≤ 1 := (div_le_one (hx_pos l)).mpr (le_of_lt hlt)
            exact le_trans (Real.log_le_log (by positivity) (by linarith)) hlog2
          _ = (nonsmall.card : ℝ) := by simp
      linarith
    have hstep1 :
        ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2 * ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
          (∑ i ∈ small, ‖(x i)⁻¹‖) ^ 2 + (nonsmall.card : ℝ) * V := by
      have hsum_le :
          ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2 * ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
            ∑ i ∈ small, (‖(x i)⁻¹‖ ^ 2 * (∑ l ∈ small, ‖x i‖ / ‖x l‖) +
              ‖(x i)⁻¹‖ ^ 2 * (nonsmall.card : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have := mul_le_mul_of_nonneg_left (hsplit_inner i hi) (sq_nonneg ‖(x i)⁻¹‖)
        linarith
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_le
      have hsq_eq :
          ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2 * (∑ l ∈ small, ‖x i‖ / ‖x l‖) =
            (∑ i ∈ small, ‖(x i)⁻¹‖) ^ 2 := by
        have hterm : ∀ i ∈ small,
            ‖(x i)⁻¹‖ ^ 2 * (∑ l ∈ small, ‖x i‖ / ‖x l‖) =
              ‖(x i)⁻¹‖ * ∑ l ∈ small, ‖(x l)⁻¹‖ := by
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          rw [norm_inv, norm_inv]
          field_simp [ne_of_gt (hx_pos i), ne_of_gt (hx_pos l)]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sq]
      rw [hsq_eq] at hsum_le
      dsimp [V]
      linarith
    -- Cauchy-Schwarz on small
    have hcs : (∑ i ∈ small, ‖(x i)⁻¹‖) ^ 2 ≤ (small.card : ℝ) * V := by
      have hnn : 0 ≤ ∑ i ∈ small, ∑ l ∈ small, (‖(x i)⁻¹‖ - ‖(x l)⁻¹‖) ^ 2 :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => sq_nonneg _))
      have hexp : ∑ i ∈ small, ∑ l ∈ small, (‖(x i)⁻¹‖ - ‖(x l)⁻¹‖) ^ 2 =
          2 * (small.card : ℝ) * V - 2 * (∑ i ∈ small, ‖(x i)⁻¹‖) ^ 2 := by
        have h1 : ∀ i ∈ small, ∑ l ∈ small, (‖(x i)⁻¹‖ - ‖(x l)⁻¹‖) ^ 2 =
            (small.card : ℝ) * ‖(x i)⁻¹‖ ^ 2 - 2 * (‖(x i)⁻¹‖ * (∑ l ∈ small, ‖(x l)⁻¹‖)) + V := by
          intro i _
          have hr : ∀ l ∈ small, (‖(x i)⁻¹‖ - ‖(x l)⁻¹‖) ^ 2 =
              ‖(x i)⁻¹‖ ^ 2 - (2 * ‖(x i)⁻¹‖) * ‖(x l)⁻¹‖ + ‖(x l)⁻¹‖ ^ 2 := fun l _ => by ring
          rw [Finset.sum_congr rfl hr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          dsimp [V]
          ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp [V]
        ring
      linarith
    have : (small.card : ℝ) * V + (nonsmall.card : ℝ) * V = (k : ℝ) * V := by
      rw [← add_mul, hcard_split]
    linarith
  -- Sum over small and nonsmall
  have hsum_small :
      (small.card : ℝ) / 4 + (V / (N : ℝ)) * (Real.log (c * (N : ℝ) * r) - (k : ℝ)) ≤
        ∑ i ∈ small, (1 - (x i)⁻¹.re) := by
    have h1 := Finset.sum_le_sum hsmall_term
    have hLHS :
        ∑ i ∈ small, (1 / 4 + (‖(x i)⁻¹‖ ^ 2 / (N : ℝ)) *
          (Real.log (c * (N : ℝ) * r) - ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖))) =
        (small.card : ℝ) / 4 + (V / (N : ℝ)) * Real.log (c * (N : ℝ) * r) -
          (1 / (N : ℝ)) * ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2 *
            ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) := by
      have hr : ∀ i ∈ small,
          1 / 4 + (‖(x i)⁻¹‖ ^ 2 / (N : ℝ)) *
            (Real.log (c * (N : ℝ) * r) - ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖)) =
          1 / 4 + (‖(x i)⁻¹‖ ^ 2 * (Real.log (c * (N : ℝ) * r) / (N : ℝ)) -
            (1 / (N : ℝ)) * (‖(x i)⁻¹‖ ^ 2 * ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖))) := by
        intro i _; ring
      rw [Finset.sum_congr rfl hr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp [V]; ring
    rw [hLHS] at h1
    have hdiv_double :
        (1 / (N : ℝ)) * ∑ i ∈ small, ‖(x i)⁻¹‖ ^ 2 *
          ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
        (1 / (N : ℝ)) * ((k : ℝ) * V) :=
      mul_le_mul_of_nonneg_left hdouble_le (by positivity)
    have hrew2 : (V / (N : ℝ)) * (Real.log (c * (N : ℝ) * r) - (k : ℝ)) =
        (V / (N : ℝ)) * Real.log (c * (N : ℝ) * r) - (1 / (N : ℝ)) * ((k : ℝ) * V) := by ring
    linarith
  have hsum_nonsmall :
      (nonsmall.card : ℝ) / 4 ≤ ∑ j ∈ nonsmall, (1 - (x j)⁻¹.re) := by
    have hterm : ∀ j ∈ nonsmall, (1 / 4 : ℝ) ≤ 1 - (x j)⁻¹.re := by
      intro j hj
      linarith [hnonsmall_re j (Finset.mem_sdiff.mp hj).2]
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have htotal_rhs :
      (∑ i ∈ small, (1 - (x i)⁻¹.re)) + (∑ j ∈ nonsmall, (1 - (x j)⁻¹.re)) =
        (k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re := by
    have hunion : small ∪ nonsmall = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ small)
    rw [← Finset.sum_union Finset.disjoint_sdiff, hunion, Finset.sum_sub_distrib]
    simp
  linarith

/-- Proposition 6.1 Beta-series expansion of `∫₀¹ (1 - z)^N ∏ (1 - γ_i z) dz` and the
    elementary symmetric bound `s! |e_s(γ)| ≤ (∑ |γ_i|)^s`. -/
theorem prop_6_1_beta_series_identity_and_bound (N k : ℕ) (γ : Fin k → ℂ) :
    let e : ℕ → ℂ := fun s =>
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s, ∏ i ∈ S, γ i
    let T : ℝ := ∑ i : Fin k, ‖γ i‖
    (∫ z in (0 : ℝ)..1, (((1 - z : ℝ) : ℂ) ^ N) * ∏ i : Fin k, (1 - γ i * (z : ℂ))) =
      ∑ s ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ s * e s *
          ((s.factorial : ℂ) / ∏ j ∈ Finset.range (s + 1), ((N + j + 1 : ℕ) : ℂ)) ∧
    ∀ s ≤ k, (s.factorial : ℝ) * ‖e s‖ ≤ T ^ s := by
  dsimp only
  set e : ℕ → ℂ := fun s =>
    ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s, ∏ i ∈ S, γ i
  set T : ℝ := ∑ i : Fin k, ‖γ i‖
  constructor
  · -- Expand ∏ i, (1 - γ i * z) = ∑ s ≤ k, (-1)^s * e s * z^s
    have hexpand : ∀ z : ℂ,
        ∏ i : Fin k, (1 - γ i * z) =
          ∑ s ∈ Finset.range (k + 1), (-1 : ℂ) ^ s * e s * z ^ s := by
      intro z
      have h1 : ∏ i : Fin k, (1 - γ i * z) =
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ i ∈ S, (-(γ i * z)) := by
        have hrew : ∀ i : Fin k, (1 - γ i * z) = (-(γ i * z)) + 1 := fun i => by ring
        simp_rw [hrew]
        rw [Finset.prod_add]
        apply Finset.sum_congr rfl
        intro S _
        simp
      rw [h1]
      have hfiber :
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ i ∈ S, (-(γ i * z)) =
            ∑ s ∈ Finset.range (k + 1),
              ∑ S ∈ ((Finset.univ : Finset (Fin k)).powerset).filter (fun S => S.card = s),
                ∏ i ∈ S, (-(γ i * z)) := by
        symm
        apply Finset.sum_fiberwise_of_maps_to
        intro S _
        rw [Finset.mem_range]
        have : S.card ≤ k := by simpa using Finset.card_le_univ S
        omega
      rw [hfiber]
      apply Finset.sum_congr rfl
      intro s _
      have hfilt :
          ((Finset.univ : Finset (Fin k)).powerset).filter (fun S => S.card = s) =
            (Finset.univ : Finset (Fin k)).powersetCard s := by
        ext S
        simp [Finset.mem_powersetCard]
      rw [hfilt]
      dsimp [e]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hprod_eq : ∏ i ∈ S, (-(γ i * z)) =
          (-1 : ℂ) ^ S.card * (∏ i ∈ S, γ i) * z ^ S.card := by
        have hrew : ∀ i ∈ S, -(γ i * z) = (-1 : ℂ) * γ i * z := fun i _ => by ring
        rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.prod_const]
      rw [hprod_eq, hScard]
    have hfun : (fun z : ℝ => (((1 - z : ℝ) : ℂ) ^ N) * ∏ i : Fin k, (1 - γ i * (z : ℂ))) =
        fun z : ℝ => ∑ s ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ s * e s) * ((((1 - z) ^ N * z ^ s : ℝ) : ℂ)) := by
      ext z
      rw [hexpand (z : ℂ), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      push_cast
      ring
    rw [hfun]
    rw [intervalIntegral.integral_finsetSum (fun s _ =>
      (by fun_prop : Continuous _).intervalIntegrable 0 1)]
    apply Finset.sum_congr rfl
    intro s _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      prop_6_1_beta_integral N s]
    push_cast
    rfl
  · -- Elementary symmetric bound: s! * ‖e s‖ ≤ T^s
    set a : Fin k → ℝ := fun i => ‖γ i‖
    set E : ℕ → ℝ := fun s =>
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s, ∏ i ∈ S, a i
    have hE_step : ∀ s : ℕ, ((s + 1 : ℕ) : ℝ) * E (s + 1) ≤ E s * T := by
      intro s
      have hET : E s * T =
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
            ∑ j : Fin k, (∏ i ∈ S, a i) * a j := by
        dsimp [E, T, a]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.mul_sum]
      have hdrop :
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
            ∑ j ∈ Finset.univ \ S, (∏ i ∈ S, a i) * a j ≤ E s * T := by
        rw [hET]
        apply Finset.sum_le_sum
        intro S _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => mul_nonneg (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (norm_nonneg _))
      have hbij :
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
            ∑ j ∈ Finset.univ \ S, (∏ i ∈ S, a i) * a j =
          ∑ S' ∈ (Finset.univ : Finset (Fin k)).powersetCard (s + 1),
            ∑ _j ∈ S', ∏ i ∈ S', a i := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨S, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hp ⊢
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j S⟩
          rw [Finset.card_insert_of_notMem hp.2, hp.1.2]
        · rintro ⟨S₁, j₁⟩ hp₁ ⟨S₂, j₂⟩ hp₂ heq
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hp₁ hp₂
          have hj : j₁ = j₂ := congr_arg Sigma.snd heq
          have hS_ins : insert j₁ S₁ = insert j₂ S₂ := congr_arg Sigma.fst heq
          subst hj
          have hS : S₁ = S₂ := by
            have h1 := congr_arg (fun U => U.erase j₁) hS_ins
            rwa [Finset.erase_insert hp₁.2, Finset.erase_insert hp₂.2] at h1
          subst hS; rfl
        · rintro ⟨S', j⟩ hp'
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp'
          refine ⟨⟨S'.erase j, j⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
              Finset.mem_univ, Finset.notMem_erase, not_false_eq_true, and_true]
            exact ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hp'.2, hp'.1.2]; omega⟩
          · simp only [Finset.insert_erase hp'.2]
        · rintro ⟨S, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hp
          rw [Finset.prod_insert hp.2, mul_comm]
      have hcard_sum :
          ∑ S' ∈ (Finset.univ : Finset (Fin k)).powersetCard (s + 1),
            ∑ _j ∈ S', ∏ i ∈ S', a i = ((s + 1 : ℕ) : ℝ) * E (s + 1) := by
        dsimp [E]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S' hS'
        have hScard : S'.card = s + 1 := (Finset.mem_powersetCard.mp hS').2
        rw [Finset.sum_const, hScard, nsmul_eq_mul]
      linarith
    have hE_ind : ∀ s : ℕ, (s.factorial : ℝ) * E s ≤ T ^ s := by
      intro s
      induction s with
      | zero =>
        simp [E]
      | succ s ih =>
        have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun i _ => norm_nonneg _)
        have hfac : ((s + 1).factorial : ℝ) = (s.factorial : ℝ) * ((s + 1 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
        rw [hfac, mul_assoc]
        calc
          (s.factorial : ℝ) * (((s + 1 : ℕ) : ℝ) * E (s + 1))
              ≤ (s.factorial : ℝ) * (E s * T) :=
                mul_le_mul_of_nonneg_left (hE_step s) (Nat.cast_nonneg _)
          _ = ((s.factorial : ℝ) * E s) * T := by ring
          _ ≤ T ^ s * T := mul_le_mul_of_nonneg_right ih hT_nn
          _ = T ^ (s + 1) := (pow_succ T s).symm
    intro s _
    have he_le : ‖e s‖ ≤ E s := by
      dsimp [e, E, a]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro S _
      rw [norm_prod]
    exact le_trans (mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg _)) (hE_ind s)

/-- Lemma 6.5(b) barrier slope error vanishing `η_V = o(k / N)`. -/
theorem lemma_6_5_eta_vanishing
    (N k : ℕ → ℕ) (S L : ℕ → ℝ) (C₁ C₂ : ℝ)
    (hN_pos : ∀ᶠ m in atTop, 0 < N m)
    (hk_inf : Tendsto (fun m => (k m : ℝ)) atTop atTop)
    (hS_inf : Tendsto S atTop atTop)
    (hkL2 : Tendsto (fun m => ((k m : ℝ) / (N m : ℝ)) * (L m) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m =>
      (C₁ * (((k m : ℝ) * L m / (N m : ℝ)) ^ 2 / S m) + C₂ / (N m : ℝ)) /
        ((k m : ℝ) / (N m : ℝ))) atTop (𝓝 0) := by
  have hk_pos : ∀ᶠ m in atTop, (0 : ℝ) < (k m : ℝ) :=
    hk_inf.eventually (Filter.eventually_gt_atTop 0)
  have hS_inv : Tendsto (fun m => (S m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hS_inf
  have hk_inv : Tendsto (fun m => ((k m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hk_inf
  have hlim : Tendsto (fun m =>
      C₁ * ((((k m : ℝ) / (N m : ℝ)) * (L m) ^ 2) * (S m)⁻¹) + C₂ * ((k m : ℝ))⁻¹)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => (((k m : ℝ) / (N m : ℝ)) * (L m) ^ 2) * (S m)⁻¹)
        atTop (𝓝 (0 * 0)) := hkL2.mul hS_inv
    rw [mul_zero] at h1
    have h2 : Tendsto (fun m => C₁ * ((((k m : ℝ) / (N m : ℝ)) * (L m) ^ 2) * (S m)⁻¹))
        atTop (𝓝 (C₁ * 0)) := h1.const_mul C₁
    have h3 : Tendsto (fun m => C₂ * ((k m : ℝ))⁻¹) atTop (𝓝 (C₂ * 0)) :=
      hk_inv.const_mul C₂
    simpa using h2.add h3
  refine hlim.congr' ?_
  filter_upwards [hN_pos, hk_pos] with m hNm hkm
  have hNR_ne : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNm)
  have hkR_ne : (k m : ℝ) ≠ 0 := ne_of_gt hkm
  field_simp [hNR_ne, hkR_ne]

end DualSmale.Proofs
end
end
