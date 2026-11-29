/-
DualSmale — height-sum inequality, local mass specialization, and layer-cake assembly.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Rational product inequality and height-sum bound -/

private lemma rational_prod_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hab : a + b < 1) :
    (1 - (a + b)) / (1 + (a + b)) ≤ ((1 - a) / (1 + a)) * ((1 - b) / (1 + b)) := by
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have hab1 : 0 < 1 + (a + b) := by linarith
  have hdiff :
      ((1 - a) / (1 + a)) * ((1 - b) / (1 + b)) - (1 - (a + b)) / (1 + (a + b)) =
        2 * a * b * (a + b) / ((1 + a) * (1 + b) * (1 + (a + b))) := by
    field_simp [ne_of_gt ha1, ne_of_gt hb1, ne_of_gt hab1]
    ring
  have hnonneg : 0 ≤ 2 * a * b * (a + b) / ((1 + a) * (1 + b) * (1 + (a + b))) :=
    div_nonneg (by positivity) (by positivity)
  linarith

private lemma rational_prod_finset {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j) (hsum : ∑ j ∈ S, a j < 1) :
    (1 - ∑ j ∈ S, a j) / (1 + ∑ j ∈ S, a j) ≤ ∏ j ∈ S, (1 - a j) / (1 + a j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hak : 0 ≤ a k := ha k (Finset.mem_insert_self k s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hsum_ins : a k + ∑ j ∈ s, a j < 1 := by
      rwa [Finset.sum_insert hks] at hsum
    have hs_nonneg : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg has
    have hsum_s : ∑ j ∈ s, a j < 1 := by linarith
    have ihs := ih has hsum_s
    rw [Finset.sum_insert hks, Finset.prod_insert hks]
    have hstep := rational_prod_step hak hs_nonneg hsum_ins
    have hfac_nonneg : 0 ≤ (1 - a k) / (1 + a k) :=
      div_nonneg (by linarith) (by linarith)
    calc
      (1 - (a k + ∑ j ∈ s, a j)) / (1 + (a k + ∑ j ∈ s, a j))
          ≤ ((1 - a k) / (1 + a k)) * ((1 - ∑ j ∈ s, a j) / (1 + ∑ j ∈ s, a j)) := hstep
      _ ≤ ((1 - a k) / (1 + a k)) * (∏ j ∈ s, (1 - a j) / (1 + a j)) :=
          mul_le_mul_of_nonneg_left ihs hfac_nonneg

private lemma finset_prod_le_prod_nonneg {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j) (hfg : ∀ j ∈ S, f j ≤ g j) :
    ∏ j ∈ S, f j ≤ ∏ j ∈ S, g j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.prod_insert hks]
    have hfk : 0 ≤ f k := hf k (Finset.mem_insert_self k s)
    have hfgk : f k ≤ g k := hfg k (Finset.mem_insert_self k s)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfgs : ∀ j ∈ s, f j ≤ g j := fun j hj => hfg j (Finset.mem_insert_of_mem hj)
    have hprod_nonneg : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg hfs
    exact mul_le_mul hfgk (ih hfs hfgs) hprod_nonneg (le_trans hfk hfgk)

/-- Height-sum algebraic inequality (`eq:height-sum`) used in Proposition 2.4 and Theorem 1.3. -/
theorem height_sum_of_blaschke_product {ι : Type*} (S : Finset ι)
    (u x : ι → ℝ) (X σ : ℝ)
    (hX : 0 < X) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hx : ∀ j ∈ S, 0 < x j)
    (hu_nonneg : ∀ j ∈ S, 0 ≤ u j)
    (hsp : ∀ j ∈ S, |X - x j| / (X + x j) ≤ u j)
    (hprod : (∏ j ∈ S, u j) ≤ Real.sqrt σ) :
    X * ((1 - Real.sqrt σ) / (1 + Real.sqrt σ)) ≤ ∑ j ∈ S, x j := by
  have _ := hu_nonneg
  have hsq_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ0
  have hsq_lt1 : Real.sqrt σ < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  set Y : ℝ := (∑ j ∈ S, x j) / X
  by_cases hY : 1 ≤ Y
  · have hfrac_le : (1 - Real.sqrt σ) / (1 + Real.sqrt σ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hXle : X ≤ ∑ j ∈ S, x j := by
      rwa [one_le_div hX] at hY
    nlinarith
  · push Not at hY
    set a : ι → ℝ := fun j => x j / X
    have ha_nonneg : ∀ j ∈ S, 0 ≤ a j := fun j hj =>
      div_nonneg (le_of_lt (hx j hj)) (le_of_lt hX)
    have hsum_a : ∑ j ∈ S, a j = Y := by
      dsimp [a, Y]
      rw [← Finset.sum_div]
    have hsum_lt1 : ∑ j ∈ S, a j < 1 := by
      rw [hsum_a]
      exact hY
    have hterm_le : ∀ j ∈ S, (1 - a j) / (1 + a j) ≤ u j := by
      intro j hj
      have haj_le : a j ≤ ∑ i ∈ S, a i :=
        Finset.single_le_sum ha_nonneg hj
      have haj_lt1 : a j < 1 := lt_of_le_of_lt haj_le hsum_lt1
      have hxj_lt : x j < X := by
        dsimp [a] at haj_lt1
        rwa [div_lt_one hX] at haj_lt1
      have hratio : (1 - a j) / (1 + a j) = |X - x j| / (X + x j) := by
        rw [abs_of_pos (by linarith)]
        dsimp [a]
        have hXne : X ≠ 0 := ne_of_gt hX
        have hsum_ne : X + x j ≠ 0 := ne_of_gt (by linarith [hx j hj])
        field_simp [hXne, hsum_ne]
      rw [hratio]
      exact hsp j hj
    have hterm_nonneg : ∀ j ∈ S, 0 ≤ (1 - a j) / (1 + a j) := by
      intro j hj
      have haj_le : a j ≤ ∑ i ∈ S, a i := Finset.single_le_sum ha_nonneg hj
      exact div_nonneg (by linarith) (by linarith [ha_nonneg j hj])
    have hprod_le : (∏ j ∈ S, (1 - a j) / (1 + a j)) ≤ ∏ j ∈ S, u j :=
      finset_prod_le_prod_nonneg S (fun j => (1 - a j) / (1 + a j)) u hterm_nonneg hterm_le
    have hrat_le : (1 - Y) / (1 + Y) ≤ Real.sqrt σ := by
      rw [← hsum_a]
      exact le_trans (rational_prod_finset S a ha_nonneg hsum_lt1) (le_trans hprod_le hprod)
    have hY_nonneg : 0 ≤ Y := by
      rw [← hsum_a]
      exact Finset.sum_nonneg ha_nonneg
    have hY1_pos : 0 < 1 + Y := by linarith
    have h1 : 1 - Y ≤ Real.sqrt σ * (1 + Y) := (div_le_iff₀ hY1_pos).mp hrat_le
    have h2 : (1 - Real.sqrt σ) / (1 + Real.sqrt σ) ≤ Y := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hX)
    dsimp [Y] at h3
    rwa [mul_div_cancel₀ _ (ne_of_gt hX)] at h3

/-! ### Proposition 2.4 specialization constant -/

/-- Exact specialization of Proposition 2.4 at `δ = 1/4` yields `1 / (25 d)`. -/
theorem prop_2_4_quarter_constant (d : ℕ) :
    4 * (1 / 4 : ℝ) * (1 - 1 / 4) ^ 2 / (3 * (1 + 1 / 4) * (4 - 1 / 4) * (d : ℝ)) =
      1 / (25 * (d : ℝ)) := by
  by_cases hd : (d : ℝ) = 0
  · simp [hd]
  · field_simp [hd]
    ring

/-! ### Layer-domain monotonicity and finite-breakpoint layer-cake assembly -/

/-- Monotonicity of nested layer domains `C_{h₂} ⊆ C_{h₁}` for `0 ≤ h₁ ≤ h₂ < 1`. -/
theorem layerDomain_antitone (P : ℂ[X]) (v c₁ : ℂ)
    {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₁₂ : h₁ ≤ h₂) (hh₂ : h₂ < 1) :
    layerDomain P v c₁ h₂ ⊆ layerDomain P v c₁ h₁ := by
  have _ := hh₁
  have _ := hh₂
  unfold layerDomain
  apply connectedComponentIn_mono c₁
  intro z hz
  rcases hz with ⟨hdisc, hnorm⟩
  set s₁ : ℝ := 1 - 3 * h₁ / 8
  set s₂ : ℝ := 1 - 3 * h₂ / 8
  have hs_le : s₂ ≤ s₁ := by
    dsimp [s₁, s₂]
    linarith
  have hdiff_nonneg : 0 ≤ s₁ - s₂ := by linarith
  refine ⟨?_, ?_⟩
  · have htri :
        ‖P.eval z - (s₁ : ℂ) * v‖ ≤ ‖P.eval z - (s₂ : ℂ) * v‖ + (s₁ - s₂) * ‖v‖ := by
      have hdecomp :
          P.eval z - (s₁ : ℂ) * v = (P.eval z - (s₂ : ℂ) * v) + (-(((s₁ - s₂ : ℝ) : ℂ) * v)) := by
        push_cast
        ring
      rw [hdecomp]
      calc
        ‖(P.eval z - (s₂ : ℂ) * v) + (-(((s₁ - s₂ : ℝ) : ℂ) * v))‖
            ≤ ‖P.eval z - (s₂ : ℂ) * v‖ + ‖-(((s₁ - s₂ : ℝ) : ℂ) * v)‖ := norm_add_le _ _
        _ = ‖P.eval z - (s₂ : ℂ) * v‖ + (s₁ - s₂) * ‖v‖ := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nonneg]
    linarith
  · have hmul : h₁ * ‖v‖ ≤ h₂ * ‖v‖ := mul_le_mul_of_nonneg_right hh₁₂ (norm_nonneg v)
    linarith

/-- Finite-breakpoint layer-cake integral inequality for a multiset of `(p, w)` pairs. -/
private lemma finite_layer_cake_induction (M : Multiset (ℝ × ℝ))
    (_hw : ∀ pw ∈ M, 0 ≤ pw.2) :
    ∀ (n : ℕ) (b : ℝ),
      0 ≤ b → b < 1 →
      ((M.map Prod.fst).toFinset.filter (fun p => b < p ∧ p < 1)).card ≤ n →
      (∀ h : ℝ, b < h → h < 1 →
        12 / 25 * (1 - h) < ((M.filter (fun pw => h < pw.1)).map Prod.snd).sum) →
      12 / 25 * ((1 - b ^ 2) - 2 / 3 * (1 - b ^ 3)) <
        (M.map (fun pw => pw.2 * ((min 1 (max b pw.1)) ^ 2 - b ^ 2))).sum := by
  intro n
  induction n with
  | zero =>
    intro b hb0 hb1 hcard hstep
    have hempty : ((M.map Prod.fst).toFinset.filter (fun p => b < p ∧ p < 1)) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hno_int : ∀ pw ∈ M, pw.1 ≤ b ∨ 1 ≤ pw.1 := by
      intro pw hpw
      by_contra h
      push Not at h
      have hmem : pw.1 ∈ (M.map Prod.fst).toFinset.filter (fun p => b < p ∧ p < 1) := by
        rw [Finset.mem_filter, Multiset.mem_toFinset]
        exact ⟨Multiset.mem_map_of_mem Prod.fst hpw, h.1, h.2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    set Cval : ℝ := ((M.filter (fun pw => 1 ≤ pw.1)).map Prod.snd).sum
    have hconst : ∀ h : ℝ, b < h → h < 1 →
        ((M.filter (fun pw => h < pw.1)).map Prod.snd).sum = Cval := by
      intro h hbh hh1
      dsimp [Cval]
      congr 2
      apply Multiset.filter_congr
      intro pw hpw
      rcases hno_int pw hpw with hle | hge
      · constructor <;> intro h' <;> linarith
      · constructor <;> intro h' <;> linarith
    have hCge : 12 / 25 * (1 - b) ≤ Cval := by
      by_contra hlt
      push Not at hlt
      set δ : ℝ := min ((1 - b) / 2) ((12 / 25 * (1 - b) - Cval) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hbh : b < b + δ := by linarith
      have hh1 : b + δ < 1 := by
        have : δ ≤ (1 - b) / 2 := min_le_left _ _
        linarith
      have h1 := hstep (b + δ) hbh hh1
      rw [hconst (b + δ) hbh hh1] at h1
      have h2 : δ ≤ (12 / 25 * (1 - b) - Cval) / 2 := min_le_right _ _
      linarith
    have hrhs :
        (M.map (fun pw => pw.2 * ((min 1 (max b pw.1)) ^ 2 - b ^ 2))).sum =
          Cval * (1 - b ^ 2) := by
      dsimp [Cval]
      rw [← Multiset.sum_map_mul_right]
      have hsplit := (Multiset.filter_add_not (fun pw : ℝ × ℝ => 1 ≤ pw.1) M).symm
      conv_lhs => rw [hsplit, Multiset.map_add, Multiset.sum_add]
      have hzero :
          ((M.filter (fun pw => ¬ 1 ≤ pw.1)).map
            (fun pw => pw.2 * ((min 1 (max b pw.1)) ^ 2 - b ^ 2))).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨pw, hpw, rfl⟩
        rcases Multiset.mem_filter.mp hpw with ⟨hpwM, hnot⟩
        have hle : pw.1 ≤ b := (hno_int pw hpwM).resolve_right hnot
        rw [max_eq_left hle, min_eq_right (le_of_lt hb1), sub_self, mul_zero]
      have hone :
          ((M.filter (fun pw => 1 ≤ pw.1)).map
            (fun pw => pw.2 * ((min 1 (max b pw.1)) ^ 2 - b ^ 2))).sum =
            ((M.filter (fun pw => 1 ≤ pw.1)).map (fun pw => pw.2 * (1 - b ^ 2))).sum := by
        congr 1
        apply Multiset.map_congr rfl
        intro pw hpw
        have hge : 1 ≤ pw.1 := (Multiset.mem_filter.mp hpw).2
        have hmax : max b pw.1 = pw.1 := max_eq_right (le_trans (le_of_lt hb1) hge)
        rw [hmax, min_eq_left hge, one_pow]
      rw [hzero, add_zero, hone]
    rw [hrhs]
    have hpoly :
        (1 - b) * (1 - b ^ 2) - ((1 - b ^ 2) - 2 / 3 * (1 - b ^ 3)) =
          (1 - b) ^ 2 * (2 + b) / 3 := by ring
    have hstrict :
        (1 - b ^ 2) - 2 / 3 * (1 - b ^ 3) < (1 - b) * (1 - b ^ 2) := by
      have h1mb : 0 < 1 - b := by linarith
      have h2pb : 0 < 2 + b := by linarith
      have : 0 < (1 - b) ^ 2 * (2 + b) / 3 := by positivity
      linarith
    have h1mb2 : 0 < 1 - b ^ 2 := by nlinarith
    nlinarith
  | succ k ih =>
    intro b hb0 hb1 hcard hstep
    set S : Finset ℝ := (M.map Prod.fst).toFinset.filter (fun p => b < p ∧ p < 1)
    by_cases hSne : S.Nonempty
    · set m : ℝ := S.min' hSne
      have hm_mem : m ∈ S := Finset.min'_mem S hSne
      have hbm : b < m := (Finset.mem_filter.mp hm_mem).2.1
      have hm1 : m < 1 := (Finset.mem_filter.mp hm_mem).2.2
      have hm0 : 0 ≤ m := by linarith
      have hno_bm : ∀ pw ∈ M, pw.1 ≤ b ∨ m ≤ pw.1 := by
        intro pw hpw
        by_contra h
        push Not at h
        have hmem : pw.1 ∈ S := by
          rw [Finset.mem_filter, Multiset.mem_toFinset]
          exact ⟨Multiset.mem_map_of_mem Prod.fst hpw, h.1, lt_trans h.2 hm1⟩
        have hmin := Finset.min'_le S pw.1 hmem
        linarith
      set Clo : ℝ := ((M.filter (fun pw => m ≤ pw.1)).map Prod.snd).sum
      have hconst_lo : ∀ h : ℝ, b < h → h < m →
          ((M.filter (fun pw => h < pw.1)).map Prod.snd).sum = Clo := by
        intro h hbh hhm
        dsimp [Clo]
        congr 2
        apply Multiset.filter_congr
        intro pw hpw
        rcases hno_bm pw hpw with hle | hge
        · constructor <;> intro h' <;> linarith
        · constructor <;> intro h' <;> linarith
      have hClo_ge : 12 / 25 * (1 - b) ≤ Clo := by
        by_contra hlt
        push Not at hlt
        set δ : ℝ := min ((m - b) / 2) ((12 / 25 * (1 - b) - Clo) / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hbh : b < b + δ := by linarith
        have hhm : b + δ < m := by
          have : δ ≤ (m - b) / 2 := min_le_left _ _
          linarith
        have h1 := hstep (b + δ) hbh (lt_trans hhm hm1)
        rw [hconst_lo (b + δ) hbh hhm] at h1
        have h2 : δ ≤ (12 / 25 * (1 - b) - Clo) / 2 := min_le_right _ _
        linarith
      have hseg_lo :
          12 / 25 * ((m ^ 2 - b ^ 2) - 2 / 3 * (m ^ 3 - b ^ 3)) <
            Clo * (m ^ 2 - b ^ 2) := by
        have hpoly :
            (1 - b) * (m ^ 2 - b ^ 2) - ((m ^ 2 - b ^ 2) - 2 / 3 * (m ^ 3 - b ^ 3)) =
              (m - b) ^ 2 * (2 * m + b) / 3 := by ring
        have hstrict :
            (m ^ 2 - b ^ 2) - 2 / 3 * (m ^ 3 - b ^ 3) < (1 - b) * (m ^ 2 - b ^ 2) := by
          have hmb : 0 < m - b := by linarith
          have h2mb : 0 < 2 * m + b := by linarith
          have : 0 < (m - b) ^ 2 * (2 * m + b) / 3 := by positivity
          linarith
        have hm2b2 : 0 < m ^ 2 - b ^ 2 := by nlinarith
        nlinarith
      -- Apply IH at m
      set Sm : Finset ℝ := (M.map Prod.fst).toFinset.filter (fun p => m < p ∧ p < 1)
      have hSm_ssub : Sm ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, lt_trans hbm hp.2.1, hp.2.2⟩
        · intro heq
          have hm_in : m ∈ Sm := by rw [heq]; exact hm_mem
          have := (Finset.mem_filter.mp hm_in).2.1
          linarith
      have hSm_card : Sm.card ≤ k := by
        have hlt := Finset.card_lt_card hSm_ssub
        omega
      have hih := ih m hm0 hm1 hSm_card (fun h hmh hh1 => hstep h (lt_trans hbm hmh) hh1)
      -- Combine the two pieces
      have hcombine :
          Clo * (m ^ 2 - b ^ 2) +
            (M.map (fun pw => pw.2 * ((min 1 (max m pw.1)) ^ 2 - m ^ 2))).sum =
          (M.map (fun pw => pw.2 * ((min 1 (max b pw.1)) ^ 2 - b ^ 2))).sum := by
        have hClo_eq :
            Clo * (m ^ 2 - b ^ 2) =
              (M.map (fun pw => if m ≤ pw.1 then pw.2 * (m ^ 2 - b ^ 2) else 0)).sum := by
          dsimp [Clo]
          rw [← Multiset.sum_map_mul_right]
          have hsplit := (Multiset.filter_add_not (fun pw : ℝ × ℝ => m ≤ pw.1) M).symm
          conv_rhs => rw [hsplit, Multiset.map_add, Multiset.sum_add]
          have h1 :
              ((M.filter (fun pw => m ≤ pw.1)).map
                (fun pw => if m ≤ pw.1 then pw.2 * (m ^ 2 - b ^ 2) else 0)).sum =
              ((M.filter (fun pw => m ≤ pw.1)).map (fun pw => pw.2 * (m ^ 2 - b ^ 2))).sum := by
            congr 1
            apply Multiset.map_congr rfl
            intro pw hpw
            simp [(Multiset.mem_filter.mp hpw).2]
          have h2 :
              ((M.filter (fun pw => ¬ m ≤ pw.1)).map
                (fun pw => if m ≤ pw.1 then pw.2 * (m ^ 2 - b ^ 2) else 0)).sum = 0 := by
            apply Multiset.sum_eq_zero
            intro x hx
            rcases Multiset.mem_map.mp hx with ⟨pw, hpw, rfl⟩
            simp [(Multiset.mem_filter.mp hpw).2]
          rw [h1, h2, add_zero]
        rw [hClo_eq, ← Multiset.sum_map_add]
        congr 1
        apply Multiset.map_congr rfl
        intro pw hpw
        rcases hno_bm pw hpw with hle | hge
        · have hnotm : ¬ m ≤ pw.1 := by linarith
          simp only [hnotm, ↓reduceIte, zero_add]
          rw [max_eq_left (le_trans hle (le_of_lt hbm)), min_eq_right (le_of_lt hm1), sub_self,
            max_eq_left hle, min_eq_right (le_of_lt hb1), sub_self]
        · simp only [hge, ↓reduceIte]
          rw [max_eq_right hge, max_eq_right (le_trans (le_of_lt hbm) hge)]
          ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ih b hb0 hb1 (by rw [show ((M.map Prod.fst).toFinset.filter (fun p => b < p ∧ p < 1)) = S from rfl, hSne, Finset.card_empty]; exact Nat.zero_le k) hstep

/-- Theorem 1.3 (`thm:linear`) layer-cake assembly (`eq:layer-bound` and `D(P, a) > 2 / (5 d)`). -/
theorem thm_1_3_layer_cake_assembly (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (hP : IsNormalized d P) (v c₁ : ℂ) (hv : 0 < ‖v‖)
    (hM : ∀ h : ℝ, 0 < h → h < 1 → 12 / 25 * (1 - h) < layerMassM P v c₁ h) :
    (∀ b : ℝ, 0 ≤ b → b < 1 → 4 / 25 * (1 - b ^ 3) < layerSecantSum P v c₁ b) ∧
    2 / (5 * (d : ℝ)) < dualSmaleD0 P := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlayer : ∀ b : ℝ, 0 ≤ b → b < 1 → 4 / 25 * (1 - b ^ 3) < layerSecantSum P v c₁ b := by
    intro b hb0 hb1
    set Cb : Multiset ℂ := (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ b)
    set M : Multiset (ℝ × ℝ) :=
      Cb.map (fun c => (‖P.eval c‖ / ‖v‖, (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2)))
    have hw : ∀ pw ∈ M, 0 ≤ pw.2 := by
      intro pw hpw
      rcases Multiset.mem_map.mp hpw with ⟨c, _, rfl⟩
      positivity
    have hstep : ∀ h : ℝ, b < h → h < 1 →
        12 / 25 * (1 - h) < ((M.filter (fun pw => h < pw.1)).map Prod.snd).sum := by
      intro h hbh hh1
      have hh0 : 0 < h := lt_of_le_of_lt hb0 hbh
      have hMh := hM h hh0 hh1
      -- Show layerMassM P v c₁ h ≤ ((M.filter (fun pw => h < pw.1)).map Prod.snd).sum
      have hle_M :
          layerMassM P v c₁ h ≤ ((M.filter (fun pw => h < pw.1)).map Prod.snd).sum := by
        unfold layerMassM
        rw [hP.1, ← Multiset.sum_map_mul_left]
        dsimp [M]
        rw [Multiset.filter_map, Multiset.map_map]
        have hsub :
            (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h) ≤
              Cb.filter (fun c => h < ‖P.eval c‖ / ‖v‖) := by
          dsimp [Cb]
          rw [Multiset.filter_filter, Multiset.le_iff_count]
          intro c
          rw [Multiset.count_filter, Multiset.count_filter]
          by_cases hc : c ∈ layerDomain P v c₁ h
          · have hmem_b : c ∈ layerDomain P v c₁ b :=
              layerDomain_antitone P v c₁ hb0 (le_of_lt hbh) hh1 hc
            have hmem_set := connectedComponentIn_subset _ _ hc
            have hlt_p : h < ‖P.eval c‖ / ‖v‖ := (lt_div_iff₀ hv).mpr hmem_set.2
            simp [hc, hmem_b, hlt_p]
          · simp [hc]
        have hmap_le :
            (((criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h)).map
              (fun c : ℂ => (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2))) ≤
            ((Cb.filter (fun c => h < ‖P.eval c‖ / ‖v‖)).map
              (fun c : ℂ => (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2))) :=
          Multiset.map_le_map hsub
        have hnonneg : ∀ x ∈ ((Cb.filter (fun c => h < ‖P.eval c‖ / ‖v‖)).map
            (fun c : ℂ => (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2))), (0 : ℝ) ≤ x := by
          intro x hx
          rcases Multiset.mem_map.mp hx with ⟨c, _, rfl⟩
          positivity
        have hsum_mono :
            (((criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h)).map
              (fun c : ℂ => (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2))).sum ≤
            ((Cb.filter (fun c => h < ‖P.eval c‖ / ‖v‖)).map
              (fun c : ℂ => (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2))).sum := by
          rcases Multiset.le_iff_exists_add.mp hmap_le with ⟨r, hr⟩
          rw [hr, Multiset.sum_add]
          have hr_nonneg : 0 ≤ r.sum :=
            Multiset.sum_nonneg (fun x hx => hnonneg x (by rw [hr]; exact Multiset.mem_add.mpr (Or.inr hx)))
          linarith
        simpa [Function.comp_def] using hsum_mono
      exact lt_of_lt_of_le hMh hle_M
    have hlc := finite_layer_cake_induction M hw
      ((M.map Prod.fst).toFinset.filter (fun p => b < p ∧ p < 1)).card b hb0 hb1 le_rfl hstep
    -- Compare b^2 * layerMassM(b) + RHS ≤ layerSecantSum(b)
    have hbase : 12 / 25 * (b ^ 2 * (1 - b)) ≤ b ^ 2 * layerMassM P v c₁ b := by
      rcases eq_or_lt_of_le hb0 with rfl | hb_pos
      · simp
      · have hMb := hM b hb_pos hb1
        have hb2 : 0 < b ^ 2 := by positivity
        nlinarith
    have hsum_le :
        b ^ 2 * layerMassM P v c₁ b +
          (M.map (fun pw => pw.2 * ((min 1 (max b pw.1)) ^ 2 - b ^ 2))).sum ≤
        layerSecantSum P v c₁ b := by
      have hMb_eq :
          b ^ 2 * layerMassM P v c₁ b =
            (Cb.map (fun c => (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2) * b ^ 2)).sum := by
        unfold layerMassM
        dsimp [Cb]
        rw [hP.1, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
        congr 1
        apply Multiset.map_congr rfl
        intro c _
        ring
      have hM_eq :
          (M.map (fun pw => pw.2 * ((min 1 (max b pw.1)) ^ 2 - b ^ 2))).sum =
            (Cb.map (fun c => (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2) *
              ((min 1 (max b (‖P.eval c‖ / ‖v‖))) ^ 2 - b ^ 2))).sum := by
        dsimp [M]
        rw [Multiset.map_map]
        rfl
      rw [hMb_eq, hM_eq, ← Multiset.sum_map_add]
      unfold layerSecantSum
      dsimp [Cb]
      rw [hP.1, ← Multiset.sum_map_mul_left]
      apply Multiset.sum_map_le_sum_map
      intro c hc
      have hc_mem : c ∈ layerDomain P v c₁ b := (Multiset.mem_filter.mp hc).2
      have hc_set := connectedComponentIn_subset _ _ hc_mem
      have hp_gt_b : b < ‖P.eval c‖ / ‖v‖ := (lt_div_iff₀ hv).mpr hc_set.2
      have hp_nonneg : 0 ≤ ‖P.eval c‖ / ‖v‖ := div_nonneg (norm_nonneg _) (le_of_lt hv)
      have hmax : max b (‖P.eval c‖ / ‖v‖) = ‖P.eval c‖ / ‖v‖ := max_eq_right (le_of_lt hp_gt_b)
      rw [hmax]
      have hmin_nonneg : 0 ≤ min 1 (‖P.eval c‖ / ‖v‖) := le_min zero_le_one hp_nonneg
      have hmin_le : min 1 (‖P.eval c‖ / ‖v‖) ≤ ‖P.eval c‖ / ‖v‖ := min_le_right _ _
      have hsq_le : (min 1 (‖P.eval c‖ / ‖v‖)) ^ 2 ≤ (‖P.eval c‖ / ‖v‖) ^ 2 :=
        pow_le_pow_left₀ hmin_nonneg hmin_le 2
      have hsimpl :
          (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2) * b ^ 2 +
            (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2) * ((min 1 (‖P.eval c‖ / ‖v‖)) ^ 2 - b ^ 2) =
          (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2) * (min 1 (‖P.eval c‖ / ‖v‖)) ^ 2 := by ring
      rw [hsimpl]
      have hw_nonneg : 0 ≤ (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2) := by positivity
      calc
        (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2) * (min 1 (‖P.eval c‖ / ‖v‖)) ^ 2
            ≤ (d : ℝ) * (‖v‖ ^ 2 / ‖c‖ ^ 2) * (‖P.eval c‖ / ‖v‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le hw_nonneg
        _ = (d : ℝ) * ‖P.eval c / c‖ ^ 2 := by
              rw [norm_div, div_pow, div_pow]
              have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv
              field_simp [hv_ne]
    have halg :
        4 / 25 * (1 - b ^ 3) =
          12 / 25 * (b ^ 2 * (1 - b)) + 12 / 25 * ((1 - b ^ 2) - 2 / 3 * (1 - b ^ 3)) := by ring
    linarith
  refine ⟨hlayer, ?_⟩
  have h0 := hlayer 0 le_rfl zero_lt_one
  have h0' : 4 / 25 < layerSecantSum P v c₁ 0 := by linarith
  have ha0 : P.derivative.eval 0 ≠ 0 := by
    rw [hP.2.2]
    exact one_ne_zero
  obtain ⟨_, _, _, ⟨c₀, _, hD_eq⟩, hD_ge⟩ := dualSmaleD_attained d hd P hP.1 0 ha0
  have hD_nonneg : 0 ≤ dualSmaleD0 P := by
    unfold dualSmaleD0
    rw [hD_eq]
    exact secantRatio_nonneg P 0 c₀
  set C0 : Multiset ℂ := (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ 0)
  have hC0_card : C0.card ≤ d - 1 := by
    have hle := Multiset.card_le_card (Multiset.filter_le (fun c => c ∈ layerDomain P v c₁ 0) (criticalCopies P))
    rwa [card_criticalCopies hd hP.1] at hle
  have hsum_bound : layerSecantSum P v c₁ 0 ≤ (d : ℝ) * (C0.card : ℝ) * (dualSmaleD0 P) ^ 2 := by
    unfold layerSecantSum
    rw [hP.1]
    have hterm : ∀ c ∈ C0, ‖P.eval c / c‖ ^ 2 ≤ (dualSmaleD0 P) ^ 2 := by
      intro c hc
      have hc_root : c ∈ criticalCopies P := (Multiset.mem_filter.mp hc).1
      have hne := derivative_ne_zero_of_natDegree hd hP.1
      have hc_crit : c ∈ criticalPoints P := (Polynomial.mem_roots hne).mp hc_root
      have hsec : secantRatio P 0 c = ‖P.eval c / c‖ := by
        unfold secantRatio
        rw [hP.2.1, hP.2.2]
        simp
      have hle : ‖P.eval c / c‖ ≤ dualSmaleD0 P := by
        rw [← hsec]
        exact hD_ge c hc_crit
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hle_sum :
        (C0.map (fun c : ℂ => ‖P.eval c / c‖ ^ 2)).sum ≤ (C0.card : ℝ) * (dualSmaleD0 P) ^ 2 := by
      have h1 : (C0.map (fun c : ℂ => ‖P.eval c / c‖ ^ 2)).sum ≤
          (C0.map (fun _ : ℂ => (dualSmaleD0 P) ^ 2)).sum :=
        Multiset.sum_map_le_sum_map _ _ hterm
      simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using h1
    have h2 := mul_le_mul_of_nonneg_left hle_sum (le_of_lt hd_pos)
    linarith
  have hC0_lt_d : (C0.card : ℝ) < (d : ℝ) := by
    have : C0.card < d := by omega
    exact Nat.cast_lt.mpr this
  have hD_pos : 0 < dualSmaleD0 P := by
    by_contra hle
    have hD0 : dualSmaleD0 P = 0 := le_antisymm (not_lt.mp hle) hD_nonneg
    rw [hD0] at hsum_bound
    simp at hsum_bound
    linarith
  have hD2_gt : (2 / (5 * (d : ℝ))) ^ 2 < (dualSmaleD0 P) ^ 2 := by
    have h1 : 4 / 25 < (d : ℝ) ^ 2 * (dualSmaleD0 P) ^ 2 := by
      have h2 : (d : ℝ) * (C0.card : ℝ) * (dualSmaleD0 P) ^ 2 <
          (d : ℝ) * (d : ℝ) * (dualSmaleD0 P) ^ 2 := by
        have hpos : 0 < (d : ℝ) * (dualSmaleD0 P) ^ 2 := by positivity
        nlinarith
      nlinarith
    have hd2_pos : 0 < (d : ℝ) ^ 2 := by positivity
    rw [div_pow, mul_pow]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith

end DualSmale.Proofs
end
end
