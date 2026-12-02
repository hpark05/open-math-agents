import OMAStatements.S_oeis_a342645

open Polynomial

namespace OMA.A342645aux
open OMA.S_oeis_a342645

lemma coeff_vanish (m s : ℕ) (hs : m < s) :
    (euler m * (X * logTail m) ^ s).coeff m = 0 := by
  rw [mul_pow, ← mul_assoc, mul_comm (euler m) (X ^ s), mul_assoc, coeff_X_pow_mul']
  rw [if_neg (by omega)]

lemma coeff_top (m : ℕ) :
    (euler m * (X * logTail m) ^ m).coeff m = (1 / 2 : ℚ) ^ m := by
  rw [mul_pow, ← mul_assoc, mul_comm (euler m) (X ^ m), mul_assoc, coeff_X_pow_mul']
  rw [if_pos le_rfl, Nat.sub_self, mul_coeff_zero, coeff_zero_eq_eval_zero,
    coeff_zero_eq_eval_zero, eval_pow]
  have h1 : (euler m).eval 0 = 1 := by
    simp [euler, eval_prod]
  have h2 : (logTail m).eval 0 = 1 / 2 := by
    simp only [logTail, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.sum_range_succ']
    simp
  rw [h1, h2, one_mul]

lemma coeff_expand (m N : ℕ) :
    (euler m * (1 + X * logTail m) ^ N).coeff m =
      ∑ s ∈ Finset.range (m + 1), (N.choose s : ℚ) * (euler m * (X * logTail m) ^ s).coeff m := by
  have h1 : (euler m * (1 + X * logTail m) ^ N).coeff m =
      ∑ s ∈ Finset.range (N + 1), (N.choose s : ℚ) * (euler m * (X * logTail m) ^ s).coeff m := by
    rw [add_comm, add_pow, Finset.mul_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [one_pow, mul_one, show ((N.choose s : ℕ) : ℚ[X]) = C (N.choose s : ℚ) by simp,
      ← mul_assoc, coeff_mul_C, mul_comm]
  rw [h1, Finset.sum_subset (s₂ := Finset.range (N + m + 1)),
    Finset.sum_subset (s₁ := Finset.range (m + 1)) (s₂ := Finset.range (N + m + 1))]
  · intro x hx; simp at hx ⊢; omega
  · intro x _ hx
    simp at hx
    rw [coeff_vanish m x (by omega), mul_zero]
  · intro x hx; simp at hx ⊢; omega
  · intro x _ hx
    simp at hx
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma shifted_monic (m s : ℕ) : ((descPochhammer ℚ s).comp (X - C (m : ℚ))).Monic :=
  (monic_descPochhammer ℚ s).comp (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; omega)

lemma shifted_natDegree (m s : ℕ) :
    ((descPochhammer ℚ s).comp (X - C (m : ℚ))).natDegree = s := by
  rw [natDegree_comp, natDegree_X_sub_C, descPochhammer_natDegree, mul_one]

end OMA.A342645aux

open OMA.A342645aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a342645.main := by
  intro m
  let c : ℕ → ℚ := fun s =>
    (OMA.S_oeis_a342645.euler m * (X * OMA.S_oeis_a342645.logTail m) ^ s).coeff m
  let R : ℚ[X] := ∑ s ∈ Finset.range m,
    C (c s / (s.factorial : ℚ)) * (descPochhammer ℚ s).comp (X - C (m : ℚ))
  let T : ℚ[X] := C (c m / (m.factorial : ℚ)) * (descPochhammer ℚ m).comp (X - C (m : ℚ))
  have hcm : c m = (1 / 2 : ℚ) ^ m := coeff_top m
  have hcm0 : c m / (m.factorial : ℚ) ≠ 0 := by
    rw [hcm]; positivity
  have hT : T.natDegree = m := by
    rw [natDegree_C_mul hcm0, shifted_natDegree]
  have hTl : T.leadingCoeff = c m / (m.factorial : ℚ) := by
    rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hcm0), (shifted_monic m m).leadingCoeff,
      mul_one]
  have hT0 : T ≠ 0 := fun h => hcm0 (by rw [← hTl, h, leadingCoeff_zero])
  have hTdeg : T.degree = (m : WithBot ℕ) := by rw [degree_eq_natDegree hT0, hT]
  have hR : R.degree < T.degree := by
    rw [hTdeg]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe m)]
    intro s hs
    have h1 := natDegree_C_mul_le (c s / (s.factorial : ℚ))
      ((descPochhammer ℚ s).comp (X - C (m : ℚ)))
    rw [shifted_natDegree] at h1
    have h2 : s < m := Finset.mem_range.mp hs
    calc _ ≤ ((C (c s / (s.factorial : ℚ)) *
          (descPochhammer ℚ s).comp (X - C (m : ℚ))).natDegree : WithBot ℕ) := degree_le_natDegree
      _ ≤ (s : WithBot ℕ) := by exact_mod_cast h1
      _ < (m : WithBot ℕ) := by exact_mod_cast h2
  have hQn : (R + T).natDegree = m := by rw [natDegree_add_eq_right_of_degree_lt hR, hT]
  have hQl : (R + T).leadingCoeff = c m / (m.factorial : ℚ) := by
    rw [leadingCoeff_add_of_degree_lt hR, hTl]
  have hQ0 : R + T ≠ 0 := fun h => hcm0 (by rw [← hQl, h, leadingCoeff_zero])
  refine ⟨descPochhammer ℚ m * (R + T), ?_, ?_, ?_⟩
  · rw [natDegree_mul (monic_descPochhammer ℚ m).ne_zero hQ0, hQn, descPochhammer_natDegree]
    ring
  · rw [leadingCoeff_mul, (monic_descPochhammer ℚ m).leadingCoeff, hQl, hcm, one_mul]
    field_simp
    rw [← mul_pow]; norm_num
  · intro n hn
    have hsum : R + T = ∑ s ∈ Finset.range (m + 1),
        C (c s / (s.factorial : ℚ)) * (descPochhammer ℚ s).comp (X - C (m : ℚ)) :=
      (Finset.sum_range_succ _ _).symm
    rw [hsum, eval_mul, descPochhammer_eval_eq_descFactorial, eval_finsetSum]
    unfold OMA.S_oeis_a342645.triangle
    rw [if_pos (Nat.sub_le n m), Nat.sub_sub_self hn, A342645aux.coeff_expand]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C, ← Nat.cast_sub hn,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    have hf : (s.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    exact mul_comm _ _
