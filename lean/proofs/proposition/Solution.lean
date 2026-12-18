import Mathlib
import Target

/-! Counterexample data for the modified separable quantum Wasserstein triangle inequality. -/

noncomputable def qwH0 : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 1 else 0

noncomputable def qwH1 : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = 0 ∧ j.val = 1 then -Complex.I
  else if i.val = 1 ∧ j.val = 0 then Complex.I
  else if i.val = 2 ∧ j.val = 2 then 1
  else if i.val = 3 ∧ j.val = 3 then -1
  else 0

noncomputable def qwH2 : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = 0 ∧ j.val = 0 then 1
  else if i.val = 1 ∧ j.val = 1 then -1
  else 0

noncomputable def qwH3 : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = 2 ∧ j.val = 3 then -Complex.I
  else if i.val = 3 ∧ j.val = 2 then Complex.I
  else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 1
  else 0

noncomputable def qwH4 : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = 4 ∧ j.val = 5 then -Complex.I
  else if i.val = 5 ∧ j.val = 4 then Complex.I
  else 0

noncomputable def qwH5 : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = 4 ∧ j.val = 4 then 1
  else if i.val = 5 ∧ j.val = 5 then -1
  else 0

noncomputable def qwH6 : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = j.val then
    (if i.val = 2 ∨ i.val = 3 then 1 else if i.val = 4 ∨ i.val = 5 then 2 else 0)
  else 0

noncomputable def qwH : Fin 7 → Matrix (Fin 6) (Fin 6) ℂ := fun n =>
  if n.val = 0 then qwH0
  else if n.val = 1 then qwH1
  else if n.val = 2 then qwH2
  else if n.val = 3 then qwH3
  else if n.val = 4 then qwH4
  else if n.val = 5 then qwH5
  else qwH6

noncomputable def qwRhoA : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = j.val ∧ (i.val = 0 ∨ i.val = 1) then 1 / 2 else 0

noncomputable def qwRhoB : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = j.val ∧ (i.val = 2 ∨ i.val = 3) then 1 / 2 else 0

noncomputable def qwRhoC : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val = j.val ∧ (i.val = 4 ∨ i.val = 5) then 1 / 2 else 0

noncomputable def qwS : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

noncomputable def qwXA (s : ℂ) : Fin 6 → ℂ := fun i =>
  if i.val = 0 then qwS else if i.val = 1 then s * qwS else 0

noncomputable def qwXB (s : ℂ) : Fin 6 → ℂ := fun i =>
  if i.val = 2 then qwS else if i.val = 3 then s * qwS else 0

noncomputable def qwYB (s : ℂ) : Fin 6 → ℂ := fun i =>
  if i.val = 2 then qwS else if i.val = 3 then s * Complex.I * qwS else 0

noncomputable def qwXC (s : ℂ) : Fin 6 → ℂ := fun i =>
  if i.val = 4 then qwS else if i.val = 5 then s * qwS else 0

noncomputable def qwWt : Fin 2 → ℝ := fun _ => 1 / 2

noncomputable def qwSgn : Fin 2 → ℂ := fun k => if k.val = 0 then 1 else -1

noncomputable def qwInner (x y : Fin 6 → ℂ) : ℂ := ∑ i : Fin 6, star (x i) * y i

noncomputable def qwExp (A : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → ℂ) : ℝ :=
  Complex.re (qwInner x (fun i => ∑ j : Fin 6, A i j * x j))

noncomputable def qwPC (x y : Fin 6 → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : Fin 7,
    (qwExp (qwH n * qwH n) x + qwExp (qwH n * qwH n) y -
      2 * qwExp (qwH n) x * qwExp (qwH n) y)

noncomputable def qwSS (A B : Matrix (Fin 6) (Fin 6) ℂ) : ℝ :=
  sInf { c : ℝ |
    ∃ (K : ℕ) (p : Fin K → ℝ) (ψ φ : Fin K → (Fin 6 → ℂ)),
      (∀ k, 0 ≤ p k) ∧
      Finset.univ.sum p = 1 ∧
      (∀ k, qwInner (ψ k) (ψ k) = 1) ∧
      (∀ k, qwInner (φ k) (φ k) = 1) ∧
      (∀ i j : Fin 6, A i j = Finset.univ.sum (fun k : Fin K =>
        Complex.ofReal (p k) * ψ k i * star (ψ k j))) ∧
      (∀ i j : Fin 6, B i j = Finset.univ.sum (fun k : Fin K =>
        Complex.ofReal (p k) * φ k i * star (φ k j))) ∧
      c = Finset.univ.sum (fun k : Fin K => p k * qwPC (ψ k) (φ k)) }

def qwDens (A : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  Matrix.IsHermitian A ∧ Matrix.trace A = 1 ∧ ∀ x : Fin 6 → ℂ, 0 ≤ qwExp A x

def qwSuppA (x : Fin 6 → ℂ) : Prop := x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0
def qwSuppB (x : Fin 6 → ℂ) : Prop := x 0 = 0 ∧ x 1 = 0 ∧ x 4 = 0 ∧ x 5 = 0
def qwSuppC (x : Fin 6 → ℂ) : Prop := x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0

/-! Basic complex arithmetic. -/

lemma qw_star_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma qw_mul_star_self (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

lemma qw_inner_self (x : Fin 6 → ℂ) :
    qwInner x x = ((∑ i : Fin 6, Complex.normSq (x i) : ℝ) : ℂ) := by
  unfold qwInner
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun i _ => qw_star_mul_self (x i))

lemma qw_unit_normSq (x : Fin 6 → ℂ) (hx : qwInner x x = 1) :
    ∑ i : Fin 6, Complex.normSq (x i) = 1 := by
  rw [qw_inner_self] at hx
  exact_mod_cast hx

lemma qw_normSq_re_im (z : ℂ) :
    Complex.normSq z = (star z * z).re := by
  rw [qw_star_mul_self]; simp

/-! Expectation formulas for the seven observables. -/

lemma qw_H0_exp (x : Fin 6 → ℂ) :
    qwExp qwH0 x = 2 * (star (x 0) * x 1).re + 2 * (star (x 2) * x 3).re := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, qwH0]
  simp
  ring_nf

lemma qw_H1_exp (x : Fin 6 → ℂ) :
    qwExp qwH1 x = 2 * (star (x 0) * x 1).im + Complex.normSq (x 2) - Complex.normSq (x 3) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, qwH1]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H2_exp (x : Fin 6 → ℂ) :
    qwExp qwH2 x = Complex.normSq (x 0) - Complex.normSq (x 1) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, qwH2]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H3_exp (x : Fin 6 → ℂ) :
    qwExp qwH3 x = 2 * (star (x 2) * x 3).im + 2 * (star (x 4) * x 5).re := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, qwH3]
  simp
  ring_nf

lemma qw_H4_exp (x : Fin 6 → ℂ) :
    qwExp qwH4 x = 2 * (star (x 4) * x 5).im := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, qwH4]
  simp
  ring_nf

lemma qw_H5_exp (x : Fin 6 → ℂ) :
    qwExp qwH5 x = Complex.normSq (x 4) - Complex.normSq (x 5) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, qwH5]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H6_exp (x : Fin 6 → ℂ) :
    qwExp qwH6 x = Complex.normSq (x 2) + Complex.normSq (x 3) +
      2 * (Complex.normSq (x 4) + Complex.normSq (x 5)) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, qwH6]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H0_sq_exp (x : Fin 6 → ℂ) :
    qwExp (qwH0 * qwH0) x = Complex.normSq (x 0) + Complex.normSq (x 1) +
      Complex.normSq (x 2) + Complex.normSq (x 3) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, Matrix.mul_apply, qwH0]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H1_sq_exp (x : Fin 6 → ℂ) :
    qwExp (qwH1 * qwH1) x = Complex.normSq (x 0) + Complex.normSq (x 1) +
      Complex.normSq (x 2) + Complex.normSq (x 3) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, Matrix.mul_apply, qwH1]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H2_sq_exp (x : Fin 6 → ℂ) :
    qwExp (qwH2 * qwH2) x = Complex.normSq (x 0) + Complex.normSq (x 1) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, Matrix.mul_apply, qwH2]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H3_sq_exp (x : Fin 6 → ℂ) :
    qwExp (qwH3 * qwH3) x = Complex.normSq (x 2) + Complex.normSq (x 3) +
      Complex.normSq (x 4) + Complex.normSq (x 5) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, Matrix.mul_apply, qwH3]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H4_sq_exp (x : Fin 6 → ℂ) :
    qwExp (qwH4 * qwH4) x = Complex.normSq (x 4) + Complex.normSq (x 5) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, Matrix.mul_apply, qwH4]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H5_sq_exp (x : Fin 6 → ℂ) :
    qwExp (qwH5 * qwH5) x = Complex.normSq (x 4) + Complex.normSq (x 5) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, Matrix.mul_apply, qwH5]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

lemma qw_H6_sq_exp (x : Fin 6 → ℂ) :
    qwExp (qwH6 * qwH6) x = Complex.normSq (x 2) + Complex.normSq (x 3) +
      4 * (Complex.normSq (x 4) + Complex.normSq (x 5)) := by
  simp only [qwExp, qwInner, Fin.sum_univ_six, Matrix.mul_apply, qwH6]
  simp
  ring_nf
  simp [Complex.normSq_apply]
  ring

/-! The pair cost written out in coordinates. -/

lemma qw_PC_expand (x y : Fin 6 → ℂ) :
    qwPC x y = (1 / 2 : ℝ) * (
      (qwExp (qwH0 * qwH0) x + qwExp (qwH0 * qwH0) y - 2 * qwExp qwH0 x * qwExp qwH0 y) +
      (qwExp (qwH1 * qwH1) x + qwExp (qwH1 * qwH1) y - 2 * qwExp qwH1 x * qwExp qwH1 y) +
      (qwExp (qwH2 * qwH2) x + qwExp (qwH2 * qwH2) y - 2 * qwExp qwH2 x * qwExp qwH2 y) +
      (qwExp (qwH3 * qwH3) x + qwExp (qwH3 * qwH3) y - 2 * qwExp qwH3 x * qwExp qwH3 y) +
      (qwExp (qwH4 * qwH4) x + qwExp (qwH4 * qwH4) y - 2 * qwExp qwH4 x * qwExp qwH4 y) +
      (qwExp (qwH5 * qwH5) x + qwExp (qwH5 * qwH5) y - 2 * qwExp qwH5 x * qwExp qwH5 y) +
      (qwExp (qwH6 * qwH6) x + qwExp (qwH6 * qwH6) y - 2 * qwExp qwH6 x * qwExp qwH6 y)) := by
  unfold qwPC
  rw [Fin.sum_univ_seven]
  simp [qwH]

lemma qw_cross_normSq (a b : ℂ) :
    (star a * b).re ^ 2 + (star a * b).im ^ 2 = Complex.normSq a * Complex.normSq b := by
  simp only [sq]
  rw [← Complex.normSq_apply, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]

/-! Costs for vectors supported in single blocks. -/

lemma qw_PC_AA (x y : Fin 6 → ℂ) (hx : qwSuppA x) (hy : qwSuppA y)
    (hx1 : qwInner x x = 1) (hy1 : qwInner y y = 1) :
    2 ≤ qwPC x y := by
  obtain ⟨hx2, hx3, hx4, hx5⟩ := hx
  obtain ⟨hy2, hy3, hy4, hy5⟩ := hy
  have nx := qw_unit_normSq x hx1
  have ny := qw_unit_normSq y hy1
  simp only [Fin.sum_univ_six, hx2, hx3, hx4, hx5, Complex.normSq_zero, add_zero] at nx
  simp only [Fin.sum_univ_six, hy2, hy3, hy4, hy5, Complex.normSq_zero, add_zero] at ny
  have cx := qw_cross_normSq (x 0) (x 1)
  have cy := qw_cross_normSq (y 0) (y 1)
  have hxx := qw_cross_normSq (x 0) (x 1)
  rw [qw_PC_expand]
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp,
    qw_H6_sq_exp, hx2, hx3, hx4, hx5, hy2, hy3, hy4, hy5, star_zero, zero_mul, mul_zero,
    Complex.zero_re, Complex.zero_im, Complex.normSq_zero]
  nlinarith [sq_nonneg ((star (x 0) * x 1).re - (star (y 0) * y 1).re),
    sq_nonneg ((star (x 0) * x 1).im - (star (y 0) * y 1).im),
    sq_nonneg (Complex.normSq (x 0) - Complex.normSq (y 0)),
    sq_nonneg (Complex.normSq (x 1) - Complex.normSq (y 1)),
    Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1),
    Complex.normSq_nonneg (y 0), Complex.normSq_nonneg (y 1)]

lemma qw_PC_BB (x y : Fin 6 → ℂ) (hx : qwSuppB x) (hy : qwSuppB y)
    (hx1 : qwInner x x = 1) (hy1 : qwInner y y = 1) :
    2 ≤ qwPC x y := by
  obtain ⟨hx0, hx1', hx4, hx5⟩ := hx
  obtain ⟨hy0, hy1', hy4, hy5⟩ := hy
  have nx := qw_unit_normSq x hx1
  have ny := qw_unit_normSq y hy1
  simp only [Fin.sum_univ_six, hx0, hx1', hx4, hx5, Complex.normSq_zero, zero_add, add_zero] at nx
  simp only [Fin.sum_univ_six, hy0, hy1', hy4, hy5, Complex.normSq_zero, zero_add, add_zero] at ny
  have cx := qw_cross_normSq (x 2) (x 3)
  have cy := qw_cross_normSq (y 2) (y 3)
  rw [qw_PC_expand]
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp,
    qw_H6_sq_exp, hx0, hx1', hx4, hx5, hy0, hy1', hy4, hy5, star_zero, mul_zero,
    Complex.zero_re, Complex.zero_im, Complex.normSq_zero]
  nlinarith [sq_nonneg ((star (x 2) * x 3).re - (star (y 2) * y 3).re),
    sq_nonneg ((star (x 2) * x 3).im - (star (y 2) * y 3).im),
    sq_nonneg (Complex.normSq (x 2) - Complex.normSq (y 2)),
    sq_nonneg (Complex.normSq (x 3) - Complex.normSq (y 3)),
    Complex.normSq_nonneg (x 2), Complex.normSq_nonneg (x 3),
    Complex.normSq_nonneg (y 2), Complex.normSq_nonneg (y 3)]

lemma qw_PC_CC (x y : Fin 6 → ℂ) (hx : qwSuppC x) (hy : qwSuppC y)
    (hx1 : qwInner x x = 1) (hy1 : qwInner y y = 1) :
    2 ≤ qwPC x y := by
  obtain ⟨hx0, hx1', hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1', hy2, hy3⟩ := hy
  have nx := qw_unit_normSq x hx1
  have ny := qw_unit_normSq y hy1
  simp only [Fin.sum_univ_six, hx0, hx1', hx2, hx3, Complex.normSq_zero, zero_add] at nx
  simp only [Fin.sum_univ_six, hy0, hy1', hy2, hy3, Complex.normSq_zero, zero_add] at ny
  have cx := qw_cross_normSq (x 4) (x 5)
  have cy := qw_cross_normSq (y 4) (y 5)
  rw [qw_PC_expand]
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp,
    qw_H6_sq_exp, hx0, hx1', hx2, hx3, hy0, hy1', hy2, hy3, star_zero, mul_zero,
    Complex.zero_re, Complex.zero_im, Complex.normSq_zero]
  nlinarith [sq_nonneg ((star (x 4) * x 5).re - (star (y 4) * y 5).re),
    sq_nonneg ((star (x 4) * x 5).im - (star (y 4) * y 5).im),
    sq_nonneg (Complex.normSq (x 4) - Complex.normSq (y 4)),
    sq_nonneg (Complex.normSq (x 5) - Complex.normSq (y 5)),
    Complex.normSq_nonneg (x 4), Complex.normSq_nonneg (x 5),
    Complex.normSq_nonneg (y 4), Complex.normSq_nonneg (y 5)]

lemma qw_PC_AC (x y : Fin 6 → ℂ) (hx : qwSuppA x) (hy : qwSuppC y)
    (hx1 : qwInner x x = 1) (hy1 : qwInner y y = 1) :
    qwPC x y = 5 := by
  obtain ⟨hx2, hx3, hx4, hx5⟩ := hx
  obtain ⟨hy0, hy1', hy2, hy3⟩ := hy
  have nx := qw_unit_normSq x hx1
  have ny := qw_unit_normSq y hy1
  simp only [Fin.sum_univ_six, hx2, hx3, hx4, hx5, Complex.normSq_zero, add_zero] at nx
  simp only [Fin.sum_univ_six, hy0, hy1', hy2, hy3, Complex.normSq_zero, zero_add] at ny
  rw [qw_PC_expand]
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp,
    qw_H6_sq_exp, hx2, hx3, hx4, hx5, hy0, hy1', hy2, hy3, star_zero, mul_zero,
    Complex.zero_re, Complex.zero_im, Complex.normSq_zero]
  linarith

/-! Support: a positive-weight vector of an ensemble is supported wherever the marginal's diagonal vanishes. -/

lemma qw_diag_zero {K : ℕ} (p : Fin K → ℝ) (ψ : Fin K → (Fin 6 → ℂ))
    (A : Matrix (Fin 6) (Fin 6) ℂ)
    (hp : ∀ k, 0 ≤ p k)
    (hA : ∀ i j : Fin 6, A i j = ∑ k : Fin K, Complex.ofReal (p k) * ψ k i * star (ψ k j))
    (i : Fin 6) (hi : A i i = 0) (k : Fin K) (hk : 0 < p k) : ψ k i = 0 := by
  have hsum : ∑ k : Fin K, p k * Complex.normSq (ψ k i) = 0 := by
    have h := hA i i
    rw [hi] at h
    have h' : ∑ k : Fin K, ((p k * Complex.normSq (ψ k i) : ℝ) : ℂ) = 0 := by
      rw [← h.symm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Complex.ofReal_mul, mul_assoc, qw_mul_star_self]
    exact_mod_cast h'
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ p k * Complex.normSq (ψ k i) :=
    fun k _ => mul_nonneg (hp k) (Complex.normSq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum k (Finset.mem_univ k)
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (ne_of_gt hk)
  · exact Complex.normSq_eq_zero.mp h0

lemma qw_rhoA_diag (i : Fin 6) (hi : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5) :
    qwRhoA i i = 0 := by
  unfold qwRhoA
  fin_cases i <;> simp_all

lemma qw_rhoB_diag (i : Fin 6) (hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 5) :
    qwRhoB i i = 0 := by
  unfold qwRhoB
  fin_cases i <;> simp_all

lemma qw_rhoC_diag (i : Fin 6) (hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) :
    qwRhoC i i = 0 := by
  unfold qwRhoC
  fin_cases i <;> simp_all

/-! The explicit eigenstate ensembles. -/

lemma qw_S_mul : qwS * qwS = 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    field_simp
    linarith [h]
  unfold qwS
  rw [← Complex.ofReal_mul, hr]
  norm_num

lemma qw_S_star : star qwS = qwS := by
  unfold qwS
  rw [Complex.star_def, Complex.conj_ofReal]

lemma qw_sgn_cases (k : Fin 2) : qwSgn k = 1 ∨ qwSgn k = -1 := by
  unfold qwSgn
  split_ifs <;> simp

lemma qw_sgn_star (k : Fin 2) : star (qwSgn k) = qwSgn k := by
  rcases qw_sgn_cases k with h | h <;> rw [h] <;> simp

lemma qw_sgn_sq (k : Fin 2) : qwSgn k * qwSgn k = 1 := by
  rcases qw_sgn_cases k with h | h <;> rw [h] <;> ring

lemma qw_sgn_sum : ∑ k : Fin 2, qwSgn k = 0 := by
  rw [Fin.sum_univ_two]
  simp [qwSgn]

lemma qw_XA_unit (k : Fin 2) : qwInner (qwXA (qwSgn k)) (qwXA (qwSgn k)) = 1 := by
  unfold qwInner qwXA
  simp only [Fin.sum_univ_six, qwXA]
  norm_num [Fin.ext_iff]
  simp only [← Complex.star_def]
  rw [qw_S_star, qw_sgn_star]
  have h1 := qw_S_mul
  have h2 := qw_sgn_sq k
  linear_combination qwS ^ 2 * h2 + 2 * h1

lemma qw_I_star : star Complex.I = -Complex.I := by
  rw [Complex.star_def, Complex.conj_I]

lemma qw_coord (x : Fin 6 → ℂ) (i : Fin 6) : (x i) = x i := rfl

lemma qw_XB_unit (k : Fin 2) : qwInner (qwXB (qwSgn k)) (qwXB (qwSgn k)) = 1 := by
  unfold qwInner qwXB
  simp only [Fin.sum_univ_six]
  norm_num [Fin.ext_iff]
  simp only [← Complex.star_def]
  rw [qw_S_star, qw_sgn_star]
  have h1 := qw_S_mul
  have h2 := qw_sgn_sq k
  linear_combination qwS ^ 2 * h2 + 2 * h1

lemma qw_XC_unit (k : Fin 2) : qwInner (qwXC (qwSgn k)) (qwXC (qwSgn k)) = 1 := by
  unfold qwInner qwXC
  simp only [Fin.sum_univ_six]
  norm_num [Fin.ext_iff]
  simp only [← Complex.star_def]
  rw [qw_S_star, qw_sgn_star]
  have h1 := qw_S_mul
  have h2 := qw_sgn_sq k
  linear_combination qwS ^ 2 * h2 + 2 * h1

lemma qw_YB_unit (k : Fin 2) : qwInner (qwYB (qwSgn k)) (qwYB (qwSgn k)) = 1 := by
  unfold qwInner qwYB
  simp only [Fin.sum_univ_six]
  norm_num [Fin.ext_iff]
  simp only [← Complex.star_def]
  rw [qw_S_star, qw_sgn_star]
  have h1 := qw_S_mul
  have h2 := qw_sgn_sq k
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-(qwS ^ 2) * Complex.I * Complex.I) * h2 + 2 * h1 + (-(qwS ^ 2)) * hI

lemma qw_wt_sum : ∑ k : Fin 2, qwWt k = 1 := by
  simp [qwWt]

lemma qw_half_sum : ∑ k : Fin 2, (Complex.ofReal (qwWt k)) = 1 := by
  simp [qwWt]

lemma qw_marg_XA (i j : Fin 6) :
    qwRhoA i j = ∑ k : Fin 2, Complex.ofReal (qwWt k) * qwXA (qwSgn k) i * star (qwXA (qwSgn k) j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, qwRhoA, qwWt, qwSgn, qwXA] <;> norm_num [Fin.ext_iff] <;>
    simp only [← Complex.star_def, qw_S_star] <;>
    first
    | rfl
    | linear_combination (-1 : ℂ) * qw_S_mul
    | linear_combination (1 / 2 : ℂ) * qw_S_mul
    | (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
       linear_combination qwS ^ 2 * hI + (-1 : ℂ) * qw_S_mul)
    | (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
       linear_combination (-(qwS ^ 2)) * hI + (1 / 2 : ℂ) * qw_S_mul)

lemma qw_marg_XB (i j : Fin 6) :
    qwRhoB i j = ∑ k : Fin 2, Complex.ofReal (qwWt k) * qwXB (qwSgn k) i * star (qwXB (qwSgn k) j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, qwRhoB, qwWt, qwSgn, qwXB] <;> norm_num [Fin.ext_iff] <;>
    simp only [← Complex.star_def, qw_S_star] <;>
    first
    | rfl
    | linear_combination (-1 : ℂ) * qw_S_mul
    | linear_combination (1 / 2 : ℂ) * qw_S_mul
    | (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
       linear_combination qwS ^ 2 * hI + (-1 : ℂ) * qw_S_mul)
    | (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
       linear_combination (-(qwS ^ 2)) * hI + (1 / 2 : ℂ) * qw_S_mul)

lemma qw_marg_YB (i j : Fin 6) :
    qwRhoB i j = ∑ k : Fin 2, Complex.ofReal (qwWt k) * qwYB (qwSgn k) i * star (qwYB (qwSgn k) j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, qwRhoB, qwWt, qwSgn, qwYB] <;> norm_num [Fin.ext_iff] <;>
    simp only [← Complex.star_def, qw_S_star] <;>
    first
    | rfl
    | linear_combination (-1 : ℂ) * qw_S_mul
    | linear_combination (1 / 2 : ℂ) * qw_S_mul
    | (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
       linear_combination qwS ^ 2 * hI + (-1 : ℂ) * qw_S_mul)
    | (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
       linear_combination (-(qwS ^ 2)) * hI + (1 / 2 : ℂ) * qw_S_mul)

lemma qw_marg_XC (i j : Fin 6) :
    qwRhoC i j = ∑ k : Fin 2, Complex.ofReal (qwWt k) * qwXC (qwSgn k) i * star (qwXC (qwSgn k) j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, qwRhoC, qwWt, qwSgn, qwXC] <;> norm_num [Fin.ext_iff] <;>
    simp only [← Complex.star_def, qw_S_star] <;>
    first
    | rfl
    | linear_combination (-1 : ℂ) * qw_S_mul
    | linear_combination (1 / 2 : ℂ) * qw_S_mul
    | (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
       linear_combination qwS ^ 2 * hI + (-1 : ℂ) * qw_S_mul)
    | (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
       linear_combination (-(qwS ^ 2)) * hI + (1 / 2 : ℂ) * qw_S_mul)

lemma qw_cost_eval (x y : Fin 6 → ℂ) (c : ℝ)
    (h : (1 / 2 : ℝ) * (
      (qwExp (qwH0 * qwH0) x + qwExp (qwH0 * qwH0) y - 2 * qwExp qwH0 x * qwExp qwH0 y) +
      (qwExp (qwH1 * qwH1) x + qwExp (qwH1 * qwH1) y - 2 * qwExp qwH1 x * qwExp qwH1 y) +
      (qwExp (qwH2 * qwH2) x + qwExp (qwH2 * qwH2) y - 2 * qwExp qwH2 x * qwExp qwH2 y) +
      (qwExp (qwH3 * qwH3) x + qwExp (qwH3 * qwH3) y - 2 * qwExp qwH3 x * qwExp qwH3 y) +
      (qwExp (qwH4 * qwH4) x + qwExp (qwH4 * qwH4) y - 2 * qwExp qwH4 x * qwExp qwH4 y) +
      (qwExp (qwH5 * qwH5) x + qwExp (qwH5 * qwH5) y - 2 * qwExp qwH5 x * qwExp qwH5 y) +
      (qwExp (qwH6 * qwH6) x + qwExp (qwH6 * qwH6) y - 2 * qwExp qwH6 x * qwExp qwH6 y)) = c) :
    qwPC x y = c := by
  rw [qw_PC_expand]; exact h

lemma qw_sqrt2_inv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma qw_PC_self_XA (k : Fin 2) : qwPC (qwXA (qwSgn k)) (qwXA (qwSgn k)) = 2 := by
  apply qw_cost_eval
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp, qw_H6_sq_exp]
  simp only [qwXA, qwS]
  fin_cases k <;>
    (norm_num [Fin.ext_iff, qwSgn, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, pow_two] <;>
     (have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
      first
      | linear_combination (-1/4 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-5/16 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-9/16 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-1/4 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (0 : ℝ) * h2))

lemma qw_PC_self_YB (k : Fin 2) : qwPC (qwYB (qwSgn k)) (qwYB (qwSgn k)) = 2 := by
  apply qw_cost_eval
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp, qw_H6_sq_exp]
  simp only [qwYB, qwS]
  fin_cases k <;>
    (norm_num [Fin.ext_iff, qwSgn, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, pow_two] <;>
     (have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
      first
      | linear_combination (-1/4 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-5/16 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-9/16 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-1/4 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (0 : ℝ) * h2))

lemma qw_PC_self_XC (k : Fin 2) : qwPC (qwXC (qwSgn k)) (qwXC (qwSgn k)) = 2 := by
  apply qw_cost_eval
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp, qw_H6_sq_exp]
  simp only [qwXC, qwS]
  fin_cases k <;>
    (norm_num [Fin.ext_iff, qwSgn, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, pow_two] <;>
     (have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
      first
      | linear_combination (-1/4 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-5/16 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-9/16 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-1/4 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (0 : ℝ) * h2))

lemma qw_PC_AB (k : Fin 2) : qwPC (qwXA (qwSgn k)) (qwXB (qwSgn k)) = 5 / 2 := by
  apply qw_cost_eval
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp, qw_H6_sq_exp]
  simp only [qwXA, qwXB, qwS]
  fin_cases k <;>
    (norm_num [Fin.ext_iff, qwSgn, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, pow_two] <;>
     (have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
      first
      | linear_combination (-1/4 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-5/16 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-9/16 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-1/4 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (0 : ℝ) * h2))

lemma qw_PC_BC (k : Fin 2) : qwPC (qwYB (qwSgn k)) (qwXC (qwSgn k)) = 5 / 2 := by
  apply qw_cost_eval
  simp only [qw_H0_exp, qw_H1_exp, qw_H2_exp, qw_H3_exp, qw_H4_exp, qw_H5_exp, qw_H6_exp,
    qw_H0_sq_exp, qw_H1_sq_exp, qw_H2_sq_exp, qw_H3_sq_exp, qw_H4_sq_exp, qw_H5_sq_exp, qw_H6_sq_exp]
  simp only [qwYB, qwXC, qwS]
  fin_cases k <;>
    (norm_num [Fin.ext_iff, qwSgn, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, pow_two] <;>
     (have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
      first
      | linear_combination (-1/4 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-5/16 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (1 : ℝ) * h2 + (-9/16 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-1/4 : ℝ) * h4
      | linear_combination (7/8 : ℝ) * h2 + (-3/8 : ℝ) * h4
      | linear_combination (0 : ℝ) * h2))

/-! Ensemble costs and bounds on the separable squared quantities. -/

lemma qw_ens_cost (ψ φ : Fin 2 → (Fin 6 → ℂ)) (c : ℝ) (h : ∀ k, qwPC (ψ k) (φ k) = c) :
    ∑ k : Fin 2, qwWt k * qwPC (ψ k) (φ k) = c := by
  simp only [h, ← Finset.sum_mul, qw_wt_sum, one_mul]

lemma qw_wt_nonneg : ∀ k : Fin 2, 0 ≤ qwWt k := fun k => by norm_num [qwWt]

lemma qw_SS_le (A B : Matrix (Fin 6) (Fin 6) ℂ) (ψ φ : Fin 2 → (Fin 6 → ℂ)) (c : ℝ)
    (hψ : ∀ k, qwInner (ψ k) (ψ k) = 1) (hφ : ∀ k, qwInner (φ k) (φ k) = 1)
    (hA : ∀ i j : Fin 6, A i j = ∑ k : Fin 2, Complex.ofReal (qwWt k) * ψ k i * star (ψ k j))
    (hB : ∀ i j : Fin 6, B i j = ∑ k : Fin 2, Complex.ofReal (qwWt k) * φ k i * star (φ k j))
    (hc : ∑ k : Fin 2, qwWt k * qwPC (ψ k) (φ k) = c) (hc0 : 0 ≤ c) :
    qwSS A B ≤ c := by
  have hmem : c ∈ { c : ℝ |
      ∃ (K : ℕ) (p : Fin K → ℝ) (ψ φ : Fin K → (Fin 6 → ℂ)),
        (∀ k, 0 ≤ p k) ∧
        Finset.univ.sum p = 1 ∧
        (∀ k, qwInner (ψ k) (ψ k) = 1) ∧
        (∀ k, qwInner (φ k) (φ k) = 1) ∧
        (∀ i j : Fin 6, A i j = Finset.univ.sum (fun k : Fin K =>
          Complex.ofReal (p k) * ψ k i * star (ψ k j))) ∧
        (∀ i j : Fin 6, B i j = Finset.univ.sum (fun k : Fin K =>
          Complex.ofReal (p k) * φ k i * star (φ k j))) ∧
        c = Finset.univ.sum (fun k : Fin K => p k * qwPC (ψ k) (φ k)) } :=
    ⟨2, qwWt, ψ, φ, qw_wt_nonneg, qw_wt_sum, hψ, hφ, hA, hB, hc.symm⟩
  unfold qwSS
  by_cases hb : BddBelow { c : ℝ |
      ∃ (K : ℕ) (p : Fin K → ℝ) (ψ φ : Fin K → (Fin 6 → ℂ)),
        (∀ k, 0 ≤ p k) ∧
        Finset.univ.sum p = 1 ∧
        (∀ k, qwInner (ψ k) (ψ k) = 1) ∧
        (∀ k, qwInner (φ k) (φ k) = 1) ∧
        (∀ i j : Fin 6, A i j = Finset.univ.sum (fun k : Fin K =>
          Complex.ofReal (p k) * ψ k i * star (ψ k j))) ∧
        (∀ i j : Fin 6, B i j = Finset.univ.sum (fun k : Fin K =>
          Complex.ofReal (p k) * φ k i * star (φ k j))) ∧
        c = Finset.univ.sum (fun k : Fin K => p k * qwPC (ψ k) (φ k)) }
  · exact csInf_le hb hmem
  · rw [Real.sInf_of_not_bddBelow hb]; exact hc0

lemma qw_supp_of_rhoA {K : ℕ} (p : Fin K → ℝ) (ψ : Fin K → (Fin 6 → ℂ))
    (hp : ∀ k, 0 ≤ p k)
    (hA : ∀ i j : Fin 6, qwRhoA i j = ∑ k : Fin K, Complex.ofReal (p k) * ψ k i * star (ψ k j))
    (k : Fin K) (hk : 0 < p k) : qwSuppA (ψ k) :=
  ⟨qw_diag_zero p ψ qwRhoA hp hA 2 (qw_rhoA_diag 2 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoA hp hA 3 (qw_rhoA_diag 3 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoA hp hA 4 (qw_rhoA_diag 4 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoA hp hA 5 (qw_rhoA_diag 5 (by decide)) k hk⟩

lemma qw_supp_of_rhoB {K : ℕ} (p : Fin K → ℝ) (ψ : Fin K → (Fin 6 → ℂ))
    (hp : ∀ k, 0 ≤ p k)
    (hA : ∀ i j : Fin 6, qwRhoB i j = ∑ k : Fin K, Complex.ofReal (p k) * ψ k i * star (ψ k j))
    (k : Fin K) (hk : 0 < p k) : qwSuppB (ψ k) :=
  ⟨qw_diag_zero p ψ qwRhoB hp hA 0 (qw_rhoB_diag 0 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoB hp hA 1 (qw_rhoB_diag 1 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoB hp hA 4 (qw_rhoB_diag 4 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoB hp hA 5 (qw_rhoB_diag 5 (by decide)) k hk⟩

lemma qw_supp_of_rhoC {K : ℕ} (p : Fin K → ℝ) (ψ : Fin K → (Fin 6 → ℂ))
    (hp : ∀ k, 0 ≤ p k)
    (hA : ∀ i j : Fin 6, qwRhoC i j = ∑ k : Fin K, Complex.ofReal (p k) * ψ k i * star (ψ k j))
    (k : Fin K) (hk : 0 < p k) : qwSuppC (ψ k) :=
  ⟨qw_diag_zero p ψ qwRhoC hp hA 0 (qw_rhoC_diag 0 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoC hp hA 1 (qw_rhoC_diag 1 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoC hp hA 2 (qw_rhoC_diag 2 (by decide)) k hk,
   qw_diag_zero p ψ qwRhoC hp hA 3 (qw_rhoC_diag 3 (by decide)) k hk⟩

lemma qw_weighted_ge {K : ℕ} (p : Fin K → ℝ) (f : Fin K → ℝ) (c : ℝ)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (hf : ∀ k, 0 < p k → c ≤ f k) :
    c ≤ ∑ k, p k * f k := by
  have h : ∑ k, p k * c ≤ ∑ k, p k * f k := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : 0 < p k
    · exact mul_le_mul_of_nonneg_left (hf k hk) (hp k)
    · have : p k = 0 := le_antisymm (not_lt.mp hk) (hp k)
      rw [this, zero_mul, zero_mul]
  rw [← Finset.sum_mul, hsum, one_mul] at h
  exact h

lemma qw_weighted_eq {K : ℕ} (p : Fin K → ℝ) (f : Fin K → ℝ) (c : ℝ)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (hf : ∀ k, 0 < p k → f k = c) :
    ∑ k, p k * f k = c := by
  have h : ∑ k, p k * f k = ∑ k, p k * c := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 0 < p k
    · rw [hf k hk]
    · have : p k = 0 := le_antisymm (not_lt.mp hk) (hp k)
      rw [this, zero_mul, zero_mul]
  rw [h, ← Finset.sum_mul, hsum, one_mul]

lemma qw_le_SS (A B : Matrix (Fin 6) (Fin 6) ℂ) (c : ℝ)
    (hne : ∃ c', c' ∈ { c : ℝ |
      ∃ (K : ℕ) (p : Fin K → ℝ) (ψ φ : Fin K → (Fin 6 → ℂ)),
        (∀ k, 0 ≤ p k) ∧
        Finset.univ.sum p = 1 ∧
        (∀ k, qwInner (ψ k) (ψ k) = 1) ∧
        (∀ k, qwInner (φ k) (φ k) = 1) ∧
        (∀ i j : Fin 6, A i j = Finset.univ.sum (fun k : Fin K =>
          Complex.ofReal (p k) * ψ k i * star (ψ k j))) ∧
        (∀ i j : Fin 6, B i j = Finset.univ.sum (fun k : Fin K =>
          Complex.ofReal (p k) * φ k i * star (φ k j))) ∧
        c = Finset.univ.sum (fun k : Fin K => p k * qwPC (ψ k) (φ k)) })
    (hlb : ∀ c' ∈ { c : ℝ |
      ∃ (K : ℕ) (p : Fin K → ℝ) (ψ φ : Fin K → (Fin 6 → ℂ)),
        (∀ k, 0 ≤ p k) ∧
        Finset.univ.sum p = 1 ∧
        (∀ k, qwInner (ψ k) (ψ k) = 1) ∧
        (∀ k, qwInner (φ k) (φ k) = 1) ∧
        (∀ i j : Fin 6, A i j = Finset.univ.sum (fun k : Fin K =>
          Complex.ofReal (p k) * ψ k i * star (ψ k j))) ∧
        (∀ i j : Fin 6, B i j = Finset.univ.sum (fun k : Fin K =>
          Complex.ofReal (p k) * φ k i * star (φ k j))) ∧
        c = Finset.univ.sum (fun k : Fin K => p k * qwPC (ψ k) (φ k)) }, c ≤ c') :
    c ≤ qwSS A B := by
  unfold qwSS
  exact le_csInf hne hlb

lemma qw_SS_AA_ge : 2 ≤ qwSS qwRhoA qwRhoA := by
  apply qw_le_SS
  · refine ⟨∑ k : Fin 2, qwWt k * qwPC (qwXA (qwSgn k)) (qwXA (qwSgn k)), ?_⟩
    exact ⟨2, qwWt, fun k => qwXA (qwSgn k), fun k => qwXA (qwSgn k), qw_wt_nonneg, qw_wt_sum,
      qw_XA_unit, qw_XA_unit, qw_marg_XA, qw_marg_XA, rfl⟩
  · rintro c' ⟨K, p, ψ, φ, hp, hsum, hψ, hφ, hA, hB, rfl⟩
    apply qw_weighted_ge p _ 2 hp hsum
    intro k hk
    exact qw_PC_AA _ _ (qw_supp_of_rhoA p ψ hp hA k hk) (qw_supp_of_rhoA p φ hp hB k hk) (hψ k) (hφ k)

lemma qw_SS_BB_ge : 2 ≤ qwSS qwRhoB qwRhoB := by
  apply qw_le_SS
  · refine ⟨∑ k : Fin 2, qwWt k * qwPC (qwYB (qwSgn k)) (qwYB (qwSgn k)), ?_⟩
    exact ⟨2, qwWt, fun k => qwYB (qwSgn k), fun k => qwYB (qwSgn k), qw_wt_nonneg, qw_wt_sum,
      qw_YB_unit, qw_YB_unit, qw_marg_YB, qw_marg_YB, rfl⟩
  · rintro c' ⟨K, p, ψ, φ, hp, hsum, hψ, hφ, hA, hB, rfl⟩
    apply qw_weighted_ge p _ 2 hp hsum
    intro k hk
    exact qw_PC_BB _ _ (qw_supp_of_rhoB p ψ hp hA k hk) (qw_supp_of_rhoB p φ hp hB k hk) (hψ k) (hφ k)

lemma qw_SS_CC_ge : 2 ≤ qwSS qwRhoC qwRhoC := by
  apply qw_le_SS
  · refine ⟨∑ k : Fin 2, qwWt k * qwPC (qwXC (qwSgn k)) (qwXC (qwSgn k)), ?_⟩
    exact ⟨2, qwWt, fun k => qwXC (qwSgn k), fun k => qwXC (qwSgn k), qw_wt_nonneg, qw_wt_sum,
      qw_XC_unit, qw_XC_unit, qw_marg_XC, qw_marg_XC, rfl⟩
  · rintro c' ⟨K, p, ψ, φ, hp, hsum, hψ, hφ, hA, hB, rfl⟩
    apply qw_weighted_ge p _ 2 hp hsum
    intro k hk
    exact qw_PC_CC _ _ (qw_supp_of_rhoC p ψ hp hA k hk) (qw_supp_of_rhoC p φ hp hB k hk) (hψ k) (hφ k)

lemma qw_SS_AC_ge : 5 ≤ qwSS qwRhoA qwRhoC := by
  apply qw_le_SS
  · refine ⟨∑ k : Fin 2, qwWt k * qwPC (qwXA (qwSgn k)) (qwXC (qwSgn k)), ?_⟩
    exact ⟨2, qwWt, fun k => qwXA (qwSgn k), fun k => qwXC (qwSgn k), qw_wt_nonneg, qw_wt_sum,
      qw_XA_unit, qw_XC_unit, qw_marg_XA, qw_marg_XC, rfl⟩
  · rintro c' ⟨K, p, ψ, φ, hp, hsum, hψ, hφ, hA, hB, rfl⟩
    have := qw_weighted_eq p (fun k => qwPC (ψ k) (φ k)) 5 hp hsum ?_
    · exact le_of_eq this.symm
    · intro k hk
      exact qw_PC_AC _ _ (qw_supp_of_rhoA p ψ hp hA k hk) (qw_supp_of_rhoC p φ hp hB k hk) (hψ k) (hφ k)

lemma qw_SS_AA_le : qwSS qwRhoA qwRhoA ≤ 2 :=
  qw_SS_le qwRhoA qwRhoA (fun k => qwXA (qwSgn k)) (fun k => qwXA (qwSgn k)) 2
    qw_XA_unit qw_XA_unit qw_marg_XA qw_marg_XA (qw_ens_cost _ _ 2 qw_PC_self_XA) (by norm_num)

lemma qw_SS_BB_le : qwSS qwRhoB qwRhoB ≤ 2 :=
  qw_SS_le qwRhoB qwRhoB (fun k => qwYB (qwSgn k)) (fun k => qwYB (qwSgn k)) 2
    qw_YB_unit qw_YB_unit qw_marg_YB qw_marg_YB (qw_ens_cost _ _ 2 qw_PC_self_YB) (by norm_num)

lemma qw_SS_CC_le : qwSS qwRhoC qwRhoC ≤ 2 :=
  qw_SS_le qwRhoC qwRhoC (fun k => qwXC (qwSgn k)) (fun k => qwXC (qwSgn k)) 2
    qw_XC_unit qw_XC_unit qw_marg_XC qw_marg_XC (qw_ens_cost _ _ 2 qw_PC_self_XC) (by norm_num)

lemma qw_SS_AB_le : qwSS qwRhoA qwRhoB ≤ 5 / 2 :=
  qw_SS_le qwRhoA qwRhoB (fun k => qwXA (qwSgn k)) (fun k => qwXB (qwSgn k)) (5 / 2)
    qw_XA_unit qw_XB_unit qw_marg_XA qw_marg_XB (qw_ens_cost _ _ (5 / 2) qw_PC_AB) (by norm_num)

lemma qw_SS_BC_le : qwSS qwRhoB qwRhoC ≤ 5 / 2 :=
  qw_SS_le qwRhoB qwRhoC (fun k => qwYB (qwSgn k)) (fun k => qwXC (qwSgn k)) (5 / 2)
    qw_YB_unit qw_XC_unit qw_marg_YB qw_marg_XC (qw_ens_cost _ _ (5 / 2) qw_PC_BC) (by norm_num)


/-! Hermiticity of the observables and density-matrix properties of the three states. -/

lemma qw_herm_of (M : Matrix (Fin 6) (Fin 6) ℂ) (h : ∀ i j, star (M j i) = M i j) :
    Matrix.IsHermitian M := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  exact h i j

lemma qw_H_herm : ∀ n, Matrix.IsHermitian (qwH n) := by
  intro n
  fin_cases n <;> simp only [qwH] <;> norm_num [Fin.ext_iff] <;>
    (apply qw_herm_of; intro i j; fin_cases i <;> fin_cases j <;>
      simp [qwH0, qwH1, qwH2, qwH3, qwH4, qwH5, qwH6, Fin.ext_iff])

lemma qw_rho_herm (R : Matrix (Fin 6) (Fin 6) ℂ)
    (h : ∀ i j, star (R j i) = R i j) : Matrix.IsHermitian R := qw_herm_of R h

lemma qw_dens_A : qwDens qwRhoA := by
  refine ⟨?_, ?_, ?_⟩
  · apply qw_herm_of; intro i j; fin_cases i <;> fin_cases j <;> norm_num [qwRhoA, Fin.ext_iff]
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, qwRhoA]; norm_num [Fin.ext_iff]
  · intro x
    unfold qwExp qwInner qwRhoA
    simp only [Fin.sum_univ_six]
    norm_num [Fin.ext_iff]
    simp [Complex.normSq_apply]
    nlinarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1),
      sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re, sq_nonneg (x 1).im]

lemma qw_dens_B : qwDens qwRhoB := by
  refine ⟨?_, ?_, ?_⟩
  · apply qw_herm_of; intro i j; fin_cases i <;> fin_cases j <;> norm_num [qwRhoB, Fin.ext_iff]
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, qwRhoB]; norm_num [Fin.ext_iff]
  · intro x
    unfold qwExp qwInner qwRhoB
    simp only [Fin.sum_univ_six]
    norm_num [Fin.ext_iff]
    simp [Complex.normSq_apply]
    nlinarith [sq_nonneg (x 2).re, sq_nonneg (x 2).im, sq_nonneg (x 3).re, sq_nonneg (x 3).im]

lemma qw_dens_C : qwDens qwRhoC := by
  refine ⟨?_, ?_, ?_⟩
  · apply qw_herm_of; intro i j; fin_cases i <;> fin_cases j <;> norm_num [qwRhoC, Fin.ext_iff]
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, qwRhoC]; norm_num [Fin.ext_iff]
  · intro x
    unfold qwExp qwInner qwRhoC
    simp only [Fin.sum_univ_six]
    norm_num [Fin.ext_iff]
    simp [Complex.normSq_apply]
    nlinarith [sq_nonneg (x 4).re, sq_nonneg (x 4).im, sq_nonneg (x 5).re, sq_nonneg (x 5).im]

/-! The modified distances and the failure of the triangle inequality. -/

lemma qw_sqrt_half_add : Real.sqrt (1 / 2) + Real.sqrt (1 / 2) = Real.sqrt 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have : (1 / 2 : ℝ) = 2 / 4 := by norm_num
  rw [this, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  field_simp
  linarith [h]

lemma qw_sqrt2_lt_sqrt3 : Real.sqrt 2 < Real.sqrt 3 :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h6 := h 6 7 (by norm_num)
  dsimp only at h6
  have hineq := h6 qwH qw_H_herm qwRhoA qwRhoB qwRhoC qw_dens_A qw_dens_B qw_dens_C
  change Real.sqrt (qwSS qwRhoA qwRhoC - (qwSS qwRhoA qwRhoA + qwSS qwRhoC qwRhoC) / 2) ≤
    Real.sqrt (qwSS qwRhoA qwRhoB - (qwSS qwRhoA qwRhoA + qwSS qwRhoB qwRhoB) / 2) +
    Real.sqrt (qwSS qwRhoB qwRhoC - (qwSS qwRhoB qwRhoB + qwSS qwRhoC qwRhoC) / 2) at hineq
  have hAA1 := qw_SS_AA_ge
  have hAA2 := qw_SS_AA_le
  have hBB1 := qw_SS_BB_ge
  have hBB2 := qw_SS_BB_le
  have hCC1 := qw_SS_CC_ge
  have hCC2 := qw_SS_CC_le
  have hAC := qw_SS_AC_ge
  have hAB := qw_SS_AB_le
  have hBC := qw_SS_BC_le
  have hleft : Real.sqrt 3 ≤
      Real.sqrt (qwSS qwRhoA qwRhoC - (qwSS qwRhoA qwRhoA + qwSS qwRhoC qwRhoC) / 2) := by
    apply Real.sqrt_le_sqrt
    linarith
  have hAB' : Real.sqrt (qwSS qwRhoA qwRhoB - (qwSS qwRhoA qwRhoA + qwSS qwRhoB qwRhoB) / 2) ≤
      Real.sqrt (1 / 2) := by
    apply Real.sqrt_le_sqrt
    linarith
  have hBC' : Real.sqrt (qwSS qwRhoB qwRhoC - (qwSS qwRhoB qwRhoB + qwSS qwRhoC qwRhoC) / 2) ≤
      Real.sqrt (1 / 2) := by
    apply Real.sqrt_le_sqrt
    linarith
  have hsum := qw_sqrt_half_add
  have hlt := qw_sqrt2_lt_sqrt3
  linarith
