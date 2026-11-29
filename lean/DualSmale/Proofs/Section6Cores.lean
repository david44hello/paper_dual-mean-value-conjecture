/-
DualSmale — Section 6 Beta integral, harmonic barrier dominance, and inner-site counting bound.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open Filter Set
open scoped Topology BigOperators

/-- Exact Beta integral `∫₀¹ (1 - z)^N z^s dz = s! / ∏_{j=0}^s (N + j + 1)` in Proposition 6.1. -/
theorem prop_6_1_beta_integral (N s : ℕ) :
    (∫ z in (0 : ℝ)..1, (1 - z) ^ N * z ^ s) =
      (s.factorial : ℝ) / (∏ j ∈ Finset.range (s + 1), ((N + j + 1 : ℕ) : ℝ)) := by
  induction s generalizing N with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    have hprod1 : (∏ j ∈ Finset.range 1, ((N + j + 1 : ℕ) : ℝ)) = ((N + 1 : ℕ) : ℝ) := by
      simp
    rw [hprod1]
    set F : ℝ → ℝ := fun z => -((1 - z) ^ (N + 1)) / ((N + 1 : ℕ) : ℝ)
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - z) ^ N) z := by
      intro z _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z :=
        HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id z)
      have h2 := (h1.pow (N + 1)).neg.div_const ((N + 1 : ℕ) : ℝ)
      convert h2 using 1
      have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
      rw [hsub]
      field_simp [hN1]
    have hint : IntervalIntegrable (fun z : ℝ => (1 - z) ^ N) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous (fun z : ℝ => (1 - z) ^ N)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    dsimp [F]
    simp
    ring
  | succ s ih =>
    -- Apply FTC to G(z) = (1 - z)^(N + 1) * z^(s + 1)
    set G : ℝ → ℝ := fun z => (1 - z) ^ (N + 1) * z ^ (s + 1)
    have hG : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G
          (-(((N + 1 : ℕ) : ℝ) * ((1 - z) ^ N * z ^ (s + 1))) +
            (((s + 1 : ℕ) : ℝ) * ((1 - z) ^ (N + 1) * z ^ s))) z := by
      intro z _
      have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (N + 1))
          (((N + 1 : ℕ) : ℝ) * (1 - z) ^ N * (-1)) z := by
        have ha := (HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id z)).pow (N + 1)
        have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
        rw [hsub] at ha
        exact ha
      have h2 : HasDerivAt (fun x : ℝ => x ^ (s + 1)) (((s + 1 : ℕ) : ℝ) * z ^ s) z := by
        simpa using hasDerivAt_pow (s + 1) z
      have hm := h1.mul h2
      convert hm using 1
      ring
    have hint1 : IntervalIntegrable
        (fun z : ℝ => -(((N + 1 : ℕ) : ℝ) * ((1 - z) ^ N * z ^ (s + 1))))
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun z : ℝ => (((s + 1 : ℕ) : ℝ) * ((1 - z) ^ (N + 1) * z ^ s)))
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hintG : IntervalIntegrable (fun z : ℝ =>
        -(((N + 1 : ℕ) : ℝ) * ((1 - z) ^ N * z ^ (s + 1))) +
          (((s + 1 : ℕ) : ℝ) * ((1 - z) ^ (N + 1) * z ^ s)))
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hintG
    have hG01 : G 1 - G 0 = 0 := by simp [G]
    rw [hG01, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    have hrel :
        ((N + 1 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..1, (1 - z) ^ N * z ^ (s + 1)) =
          ((s + 1 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..1, (1 - z) ^ (N + 1) * z ^ s) := by
      linarith
    rw [ih (N + 1)] at hrel
    have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hprod_shift :
        ∏ j ∈ Finset.range (s + 2), ((N + j + 1 : ℕ) : ℝ) =
          ((N + 1 : ℕ) : ℝ) * ∏ j ∈ Finset.range (s + 1), (((N + 1) + j + 1 : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ']
      simp only [add_zero]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have : N + (j + 1) + 1 = N + 1 + j + 1 := by omega
      rw [this]
    have hfac : ((s + 1).factorial : ℝ) = ((s + 1 : ℕ) : ℝ) * (s.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hprod_shift, hfac]
    have hI_eq :
        (∫ z in (0 : ℝ)..1, (1 - z) ^ N * z ^ (s + 1)) =
          (((s + 1 : ℕ) : ℝ) * ((s.factorial : ℝ) /
            ∏ j ∈ Finset.range (s + 1), (((N + 1) + j + 1 : ℕ) : ℝ))) /
            ((N + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hN1_ne, mul_comm]
      exact hrel
    rw [hI_eq]
    have hprod_ne : (∏ j ∈ Finset.range (s + 1), (((N + 1) + j + 1 : ℕ) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN1_ne, hprod_ne]

/-- Harmonic barrier dominance `ρ² Re(1 / (w - 2π i m)) ≥ Re w` on `|w - 2π i m| ≤ ρ` in Lemma 6.5(b). -/
theorem lemma_6_5_barrier_dominance (w : ℂ) (m : ℤ) (ρ : ℝ)
    (hg : 0 < w.re)
    (hne : w - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0)
    (hdist : ‖w - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ ρ) :
    w.re ≤ ρ ^ 2 * (1 / (w - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re := by
  set u : ℂ := w - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
  have hu_re : u.re = w.re := by
    dsimp [u]
    simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := pow_pos hu_pos 2
  have hu_sq_le : ‖u‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (le_of_lt hu_pos) hdist 2
  have hinv_re : (1 / u).re = w.re / ‖u‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, hu_re]
    simp
  rw [hinv_re]
  have h1 : w.re * ‖u‖ ^ 2 ≤ w.re * ρ ^ 2 := mul_le_mul_of_nonneg_left hu_sq_le (le_of_lt hg)
  have h2 : w.re ≤ ρ ^ 2 * (w.re / ‖u‖ ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ hu_sq_pos]
    linarith
  exact h2

/-- Logarithmic inner-site counting bound `Λ(ρ) ≤ 2 k + k log(1 + ρ N / (c k²))` in Section 6.2. -/
theorem lemma_6_2_counting_Lambda_bound (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ)
    (x : Fin k → ℝ) (hx_pos : ∀ j, 0 < x j)
    (hx_lower : ∀ j : Fin k, c * ((j.1 + 1 : ℝ) ^ 2) / (N : ℝ) ≤ (N : ℝ) * x j) :
    (∑ j : Fin k, Real.log (1 + ρ / ((N : ℝ) * x j))) ≤
      (k : ℝ) * (2 + Real.log (1 + ρ * (N : ℝ) / (c * (k : ℝ) ^ 2))) := by
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set A : ℝ := ρ * (N : ℝ) / (c * (k : ℝ) ^ 2)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hterm : ∀ j : Fin k,
      Real.log (1 + ρ / ((N : ℝ) * x j)) ≤
        Real.log (1 + A) + 2 * Real.log ((k : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) := by
    intro j
    set m : ℝ := ((j.1 + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hm_le_k : m ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt)
    have hkm_ge1 : 1 ≤ (k : ℝ) / m := (one_le_div hm_pos).mpr hm_le_k
    have hkm_sq_ge1 : 1 ≤ ((k : ℝ) / m) ^ 2 := by nlinarith
    have hNx_pos : 0 < (N : ℝ) * x j := mul_pos hNR_pos (hx_pos j)
    have hlow : c * m ^ 2 / (N : ℝ) ≤ (N : ℝ) * x j := by
      have hm_eq : m = (j.1 : ℝ) + 1 := by dsimp [m]; push_cast; rfl
      rw [hm_eq]
      exact hx_lower j
    have hdiv_le : ρ / ((N : ℝ) * x j) ≤ A * ((k : ℝ) / m) ^ 2 := by
      have h1 : ρ / ((N : ℝ) * x j) ≤ ρ / (c * m ^ 2 / (N : ℝ)) :=
        div_le_div_of_nonneg_left (le_of_lt hρ) (by positivity) hlow
      have h2 : ρ / (c * m ^ 2 / (N : ℝ)) = A * ((k : ℝ) / m) ^ 2 := by
        dsimp [A]
        field_simp [ne_of_gt hc, ne_of_gt hm_pos, ne_of_gt hNR_pos, ne_of_gt hkR_pos]
      linarith
    have harg_le : 1 + ρ / ((N : ℝ) * x j) ≤ (1 + A) * ((k : ℝ) / m) ^ 2 := by
      have h1 : 1 + A * ((k : ℝ) / m) ^ 2 ≤ ((k : ℝ) / m) ^ 2 + A * ((k : ℝ) / m) ^ 2 := by
        linarith
      linarith
    have hlog_le : Real.log (1 + ρ / ((N : ℝ) * x j)) ≤ Real.log ((1 + A) * ((k : ℝ) / m) ^ 2) :=
      Real.log_le_log (by positivity) harg_le
    have hlog_eq : Real.log ((1 + A) * ((k : ℝ) / m) ^ 2) =
        Real.log (1 + A) + 2 * Real.log ((k : ℝ) / m) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    linarith
  have hsum_le :
      ∑ j : Fin k, Real.log (1 + ρ / ((N : ℝ) * x j)) ≤
        (k : ℝ) * Real.log (1 + A) + 2 * ∑ j : Fin k, Real.log ((k : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) := by
    have h1 :
        ∑ j : Fin k, Real.log (1 + ρ / ((N : ℝ) * x j)) ≤
          ∑ j : Fin k, (Real.log (1 + A) + 2 * Real.log ((k : ℝ) / ((j.1 + 1 : ℕ) : ℝ))) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at h1
    exact h1
  -- Bound ∑_{j : Fin k} log(k / (j + 1)) = log(k^k / k!) ≤ k via Taylor term of exp k
  have hstirling : ∑ j : Fin k, Real.log ((k : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) ≤ (k : ℝ) := by
    have hlog_prod :
        ∑ j : Fin k, Real.log ((k : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) =
          Real.log (∏ j : Fin k, ((k : ℝ) / ((j.1 + 1 : ℕ) : ℝ))) := by
      rw [Real.log_prod]
      intro j _
      exact div_ne_zero (ne_of_gt hkR_pos) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    have hprod_fac : ∏ j : Fin k, (((j.1 + 1 : ℕ) : ℝ)) = (k.factorial : ℝ) := by
      have h1 : ∏ j : Fin k, (j.1 + 1) = k.factorial := by
        rw [Fin.prod_univ_eq_prod_range (fun i => i + 1)]
        clear hk hkR_pos hA_pos hterm hsum_le hlog_prod hx_lower hx_pos x
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Nat.factorial_succ, ih, mul_comm]
      exact_mod_cast h1
    have hprod_eq : ∏ j : Fin k, ((k : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) =
        (k : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod_fac]
    have hterm_le_exp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
      have hsum_exp := Real.sum_le_exp_of_nonneg (le_of_lt hkR_pos) (k + 1)
      have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
      have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
          ∑ m ∈ Finset.range (k + 1), (k : ℝ) ^ m / (m.factorial : ℝ) :=
        Finset.single_le_sum (f := fun m : ℕ => (k : ℝ) ^ m / (m.factorial : ℝ))
          (fun m _ => by positivity) hmem
      exact le_trans hsingle hsum_exp
    rw [hlog_prod, hprod_eq]
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 := Real.log_le_log (by positivity) hterm_le_exp
    rwa [Real.log_exp] at h1
  linarith

end DualSmale.Proofs
end
end
