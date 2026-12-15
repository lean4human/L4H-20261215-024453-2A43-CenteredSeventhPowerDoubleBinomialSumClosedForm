import Target

open Finset
open scoped BigOperators

private theorem Seven.sum_centered (n : ℕ) (f : ℤ → ℚ) :
    (∑ i ∈ Icc (-(n : ℤ)) n, f i) =
      ∑ k ∈ range (2 * n + 1), f ((k : ℤ) - n) := by
  symm
  apply sum_nbij' (fun k : ℕ => (k : ℤ) - n) (fun i : ℤ => (i + n).toNat)
  · intro k hk
    simp only [mem_range, mem_Icc] at *
    omega
  · intro i hi
    simp only [mem_range, mem_Icc] at *
    omega
  · intro k _
    simp
  · intro i hi
    simp only [mem_Icc] at hi
    exact sub_eq_of_eq_add (Int.toNat_of_nonneg (by omega))
  · intros
    rfl

private noncomputable def Seven.weight (n k : ℕ) : ℚ := ((2 * n).choose k : ℚ)

private theorem Seven.weight_boundary (n : ℕ) : Seven.weight n (2 * n + 1) = 0 := by
  unfold Seven.weight
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  rfl

private theorem Seven.adjacent (n k : ℕ) (hk : k ≤ 2 * n) :
    ((k : ℚ) + 1) * Seven.weight n (k + 1) =
      (2 * (n : ℚ) - k) * Seven.weight n k := by
  have h := congrArg (fun a : ℕ => (a : ℚ)) (Nat.choose_succ_right_eq (2 * n) k)
  push_cast [Nat.cast_sub hk] at h
  unfold Seven.weight
  linear_combination h

private theorem Seven.half_square (f : ℕ → ℕ → ℚ) (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, f i j) = 2 * ∑ i ∈ range m, ∑ j ∈ range i, f i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun i => ∑ j ∈ range (m + 1), f i j),
      sum_range_succ (fun i => ∑ j ∈ range i, f i j)]
    simp_rw [sum_range_succ (f _), sum_add_distrib, hd, add_zero]
    rw [ih, sum_congr rfl (fun i _ => hs i m)]
    ring

-- Summation by parts over the strict lower triangle.
private theorem Seven.sum_flux (w b : ℕ → ℚ) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range i,
      (w j * (b i - b (i + 1)) - w i * (b j - b (j + 1)))) =
    (∑ i ∈ range m, w i * (b i + b (i + 1))) -
      (b 0 + b m) * ∑ i ∈ range m, w i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => w i * _), sum_range_succ w,
      sum_sub_distrib, ← sum_mul, ← mul_sum, sum_range_sub']
    ring

-- The first difference generates the odd power against the binomial weight.
private def Seven.firstPotential (n x : ℚ) : ℚ :=
  let u := x * (x - 1)
  ((n + u) * (6 * n^2 - 8 * n + 3) + 3 * (n - 1) * u^2 + u^3) / 2

private noncomputable def Seven.firstFlux (n k : ℕ) : ℚ :=
  (k : ℚ) * Seven.weight n k * Seven.firstPotential n ((k : ℚ) - n)

private theorem Seven.first_diff (n k : ℕ) (hk : k ≤ 2 * n) :
    Seven.firstFlux n k - Seven.firstFlux n (k + 1) =
      Seven.weight n k * ((k : ℚ) - n)^7 := by
  unfold Seven.firstFlux
  push_cast
  rw [Seven.adjacent n k hk]
  unfold Seven.firstPotential
  ring

private def Seven.denominator (n : ℚ) : ℚ := (4*n - 1) * (4*n - 3) * (4*n - 5)

-- The second difference removes the nonconstant terms against the squared weight.
private def Seven.secondPotential (n x : ℚ) : ℚ :=
  let u := x * (x - 1)
  (2*x - 1) *
    ((n - 1) * (147*n^4 - 437*n^3 + 467*n^2 - 227*n + 45) +
      (4*n - 1) * (17*n^3 - 62*n^2 + 75*n - 28) * u +
      (n - 3) * (4*n - 3) * (4*n - 1) * u^2)

private noncomputable def Seven.secondFlux (n k : ℕ) : ℚ :=
  ((k : ℚ) * Seven.weight n k)^2 * Seven.secondPotential n ((k : ℚ) - n)

private theorem Seven.second_diff (n k : ℕ) (hk : k ≤ 2 * n) :
    Seven.denominator n * (2 * (Seven.weight n k *
      (Seven.firstFlux n k + Seven.firstFlux n (k + 1)))) =
    Seven.secondFlux n k - Seven.secondFlux n (k + 1) +
      (2 * (n : ℚ)^2 * brentS71Polynomial n) * Seven.weight n k ^ 2 := by
  unfold Seven.firstFlux Seven.secondFlux
  push_cast
  rw [Seven.adjacent n k hk]
  unfold Seven.denominator Seven.firstPotential Seven.secondPotential brentS71Polynomial
  ring

private theorem Seven.reduce_sum (n : ℕ) :
    brentS71 n = 2 * ∑ i ∈ range (2 * n + 1),
      Seven.weight n i * (Seven.firstFlux n i + Seven.firstFlux n (i + 1)) := by
  unfold brentS71
  rw [Seven.sum_centered]
  simp_rw [Seven.sum_centered n]
  let f (i j : ℕ) :=
    Seven.weight n i * Seven.weight n j * |((i : ℚ) - n)^7 - ((j : ℚ) - n)^7|
  have hIndex (i : ℕ) : ((n : ℤ) + ((i : ℤ) - n)).toNat = i := by omega
  simp_rw [hIndex, Int.cast_sub, Int.cast_natCast]
  change (∑ i ∈ range (2 * n + 1), ∑ j ∈ range (2 * n + 1), f i j) = _
  rw [Seven.half_square f (by
    intro i j
    simp only [f, abs_sub_comm]
    ring) (by simp [f])]
  congr 1
  have hOdd : Odd (7 : ℕ) := by decide
  have term (i : ℕ) (hi : i ∈ range (2 * n + 1)) (j : ℕ) (hj : j ∈ range i) :
      f i j =
        Seven.weight n j * (Seven.firstFlux n i - Seven.firstFlux n (i + 1)) -
        Seven.weight n i * (Seven.firstFlux n j - Seven.firstFlux n (j + 1)) := by
    have hij : j ≤ i := Nat.le_of_lt (mem_range.mp hj)
    have hq : (j : ℚ) ≤ i := by exact_mod_cast hij
    have hpow := hOdd.strictMono_pow.monotone (sub_le_sub_right hq (n : ℚ))
    have hi' : i ≤ 2 * n := by simpa using hi
    dsimp only [f]
    rw [abs_of_nonneg (sub_nonneg.mpr hpow)]
    linear_combination -Seven.weight n j * Seven.first_diff n i hi' +
      Seven.weight n i * Seven.first_diff n j (hij.trans hi')
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => term i hi j hj)), Seven.sum_flux]
  simp [Seven.firstFlux, Seven.weight_boundary]

private theorem Seven.scaled_sum (n : ℕ) :
    Seven.denominator n * brentS71 n =
      (2 * (n : ℚ)^2 * brentS71Polynomial n) * ((4 * n).choose (2*n) : ℚ) := by
  rw [Seven.reduce_sum, mul_sum, mul_sum]
  simp_rw [← mul_assoc (Seven.denominator _) 2, mul_assoc (Seven.denominator _) 2]
  rw [sum_congr rfl (fun i hi => Seven.second_diff n i (by simpa using hi)),
    sum_add_distrib, sum_range_sub', ← mul_sum]
  have hV := congrArg (fun a : ℕ => (a : ℚ)) (Nat.sum_range_choose_sq (2 * n))
  push_cast at hV
  rw [show 2 * (2 * n) = 4 * n by omega] at hV
  have firstZero : Seven.secondFlux n 0 = 0 := by simp [Seven.secondFlux]
  have lastZero : Seven.secondFlux n (2 * n + 1) = 0 := by simp [Seven.secondFlux, Seven.weight_boundary]
  rw [firstZero, lastZero, sub_self, zero_add]
  simp_rw [Seven.weight]
  rw [hV]

private theorem Seven.choose_step (n k : ℕ) (hk : k ≤ n + 1) :
    ((n.choose k : ℕ) : ℚ) * ((n : ℚ) + 1) =
      (((n + 1).choose k : ℕ) : ℚ) * ((n : ℚ) + 1 - k) := by
  have h := congrArg (fun t : ℕ => (t : ℚ)) (Nat.choose_mul_succ_eq n k)
  push_cast [Nat.cast_sub hk] at h
  exact h

private theorem Seven.choose_shift (n : ℕ) (hn : 2 ≤ n) :
    (2 * (n : ℚ) - 2) * ((4*n).choose (2*n) : ℚ) =
      (4 * (n : ℚ) - 1) * (((4*n - 3).choose (2*n - 3) : ℕ) : ℚ) * 4 := by
  have h₁ := Seven.choose_step (4*n-1) (2*n) (by omega)
  have h₂ := Seven.choose_step (4*n-2) (2*n) (by omega)
  have h₃ := Seven.choose_step (4*n-3) (2*n) (by omega)
  rw [show 4*n-1+1 = 4*n by omega] at h₁
  rw [show 4*n-2+1 = 4*n-1 by omega] at h₂
  rw [show 4*n-3+1 = 4*n-2 by omega] at h₃
  rw [Nat.choose_symm_of_eq_add (n := 4*n-3) (a := 2*n-3) (b := 2*n) (by omega)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 4*n), Nat.cast_sub (by omega : 2 ≤ 4*n),
    Nat.cast_sub (by omega : 3 ≤ 4*n)] at h₁ h₂ h₃
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℚ) ≠ 0 := by linarith
  have hna : (2 * (n : ℚ) - 1) ≠ 0 := by linarith
  have hA : ((4*n).choose (2*n) : ℚ) = 2 * ((4*n-1).choose (2*n) : ℚ) := by
    apply mul_right_cancel₀ hn0
    linear_combination -h₁ / 2
  rw [hA]
  apply mul_right_cancel₀ hna
  linear_combination -2 * (2 * (n : ℚ) - 2) * h₂ -
    2 * (4 * (n : ℚ) - 1) * h₃

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro n hn
    have hs := Seven.scaled_sum n
    have hshift := Seven.choose_shift n hn
    have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have h₁ : (4 * (n : ℚ) - 1) ≠ 0 := by linarith
    have h₂ : (4 * (n : ℚ) - 3) ≠ 0 := by linarith
    have h₃ : (4 * (n : ℚ) - 5) ≠ 0 := by linarith
    have h₄ : (4 * (n : ℚ) - 4) ≠ 0 := by linarith
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero h₂ h₄) h₃)).mpr
    apply mul_right_cancel₀ h₁
    unfold Seven.denominator at hs
    linear_combination (4 * (n : ℚ) - 4) * hs +
      (4 * (n : ℚ)^2 * brentS71Polynomial n) * hshift
  · have hs := Seven.scaled_sum 1
    norm_num [Seven.denominator, brentS71Polynomial, Nat.choose] at hs
    linarith
