import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Real.Sign

open scoped BigOperators Matrix Kronecker InnerProductSpace Matrix.Norms.Frobenius
open Matrix Complex

abbrev HuynhVuPrecession.SpinIndex (n : ℕ) := Fin (n + 1)
abbrev HuynhVuPrecession.SpinVector (n : ℕ) := EuclideanSpace ℂ (HuynhVuPrecession.SpinIndex n)
abbrev HuynhVuPrecession.SpinMatrix (n : ℕ) :=
  Matrix (HuynhVuPrecession.SpinIndex n) (HuynhVuPrecession.SpinIndex n) ℂ


/-- The raising operator in the spin-n/2 basis, ordered by decreasing magnetic number. -/
noncomputable def HuynhVuPrecession.Jplus (n : ℕ) : HuynhVuPrecession.SpinMatrix n := fun i r =>
  let j : ℝ := (n : ℝ) / 2
  let m : ℝ := j - r.val
  if i.val + 1 = r.val then (Real.sqrt (j * (j + 1) - m * (m + 1)) : ℂ) else 0

noncomputable def HuynhVuPrecession.Jx (n : ℕ) : HuynhVuPrecession.SpinMatrix n :=
  (1 / 2 : ℂ) • (HuynhVuPrecession.Jplus n + (HuynhVuPrecession.Jplus n)ᴴ)

noncomputable def HuynhVuPrecession.Jy (n : ℕ) : HuynhVuPrecession.SpinMatrix n :=
  (1 / (2 * I) : ℂ) • (HuynhVuPrecession.Jplus n - (HuynhVuPrecession.Jplus n)ᴴ)

noncomputable def HuynhVuPrecession.total (K : ℕ) (A : HuynhVuPrecession.SpinMatrix 2) (B : HuynhVuPrecession.SpinMatrix K) :
    Matrix (HuynhVuPrecession.SpinIndex 2 × HuynhVuPrecession.SpinIndex K) (HuynhVuPrecession.SpinIndex 2 × HuynhVuPrecession.SpinIndex K) ℂ :=
  A ⊗ₖ (1 : HuynhVuPrecession.SpinMatrix K) + (1 : HuynhVuPrecession.SpinMatrix 2) ⊗ₖ B

noncomputable def HuynhVuPrecession.theta (K : ℕ) (k : Fin K) : ℝ :=
  2 * Real.pi * k.val / K

/-- The total component of angular momentum in direction k, Eq. (1). -/
noncomputable def HuynhVuPrecession.Jk (K : ℕ) (k : Fin K) :
    Matrix (HuynhVuPrecession.SpinIndex 2 × HuynhVuPrecession.SpinIndex K) (HuynhVuPrecession.SpinIndex 2 × HuynhVuPrecession.SpinIndex K) ℂ :=
  (Real.cos (HuynhVuPrecession.theta K k) : ℂ) • HuynhVuPrecession.total K (HuynhVuPrecession.Jx 2) (HuynhVuPrecession.Jx K) +
    (Real.sin (HuynhVuPrecession.theta K k) : ℂ) • HuynhVuPrecession.total K (HuynhVuPrecession.Jy 2) (HuynhVuPrecession.Jy K)

/-- The positive-outcome weight, including half weight at zero. -/
noncomputable def HuynhVuPrecession.positiveWeight (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then 1 / 2 else 0

noncomputable def HuynhVuPrecession.pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (h : H.IsHermitian) : Matrix ι ι ℂ :=
  h.cfc HuynhVuPrecession.positiveWeight

/-- The precession score observable, Eq. (3). -/
noncomputable def HuynhVuPrecession.Q (K : ℕ) :
    Matrix (HuynhVuPrecession.SpinIndex 2 × HuynhVuPrecession.SpinIndex K) (HuynhVuPrecession.SpinIndex 2 × HuynhVuPrecession.SpinIndex K) ℂ :=
  (1 / K : ℂ) • ∑ k : Fin K, HuynhVuPrecession.pos (by
    have hx (n : ℕ) : (HuynhVuPrecession.Jx n).IsHermitian :=
      (isHermitian_add_transpose_self (HuynhVuPrecession.Jplus n)).smul (by simp)
    have hy (n : ℕ) : (HuynhVuPrecession.Jy n).IsHermitian := by
      change ((1 / (2 * I) : ℂ) • (HuynhVuPrecession.Jplus n - (HuynhVuPrecession.Jplus n)ᴴ))ᴴ = _
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      have hc : star (1 / (2 * I) : ℂ) = -(1 / (2 * I) : ℂ) := by simp
      rw [hc, ← neg_sub (HuynhVuPrecession.Jplus n) (HuynhVuPrecession.Jplus n)ᴴ, neg_smul, smul_neg, neg_neg]
      rfl
    have ht (A : HuynhVuPrecession.SpinMatrix 2) (B : HuynhVuPrecession.SpinMatrix K)
        (hA : A.IsHermitian) (hB : B.IsHermitian) : (HuynhVuPrecession.total K A B).IsHermitian := by
      change (A ⊗ₖ (1 : HuynhVuPrecession.SpinMatrix K) + (1 : HuynhVuPrecession.SpinMatrix 2) ⊗ₖ B)ᴴ = _
      rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
        hA.eq, hB.eq, conjTranspose_one, conjTranspose_one]
      rfl
    exact ((ht _ _ (hx 2) (hx K)).smul (by
      simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal])).add
      ((ht _ _ (hy 2) (hy K)).smul (by
        simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]))
    : (HuynhVuPrecession.Jk K k).IsHermitian)

noncomputable def HuynhVuPrecession.productVector (K : ℕ) (a : HuynhVuPrecession.SpinVector 2)
    (b : HuynhVuPrecession.SpinVector K) : EuclideanSpace ℂ (HuynhVuPrecession.SpinIndex 2 × HuynhVuPrecession.SpinIndex K) :=
  WithLp.toLp 2 fun i => a i.1 * b i.2

/-- The pure product scores over the two unit spheres, as in Eq. (10). -/
noncomputable def HuynhVuPrecession.scores (K : ℕ) : Set ℝ :=
  {t | ∃ (a : HuynhVuPrecession.SpinVector 2) (b : HuynhVuPrecession.SpinVector K), ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
    t = (star (HuynhVuPrecession.productVector K a b).ofLp ⬝ᵥ (HuynhVuPrecession.Q K *ᵥ (HuynhVuPrecession.productVector K a b).ofLp)).re}

noncomputable def HuynhVuPrecession.c (K : ℕ) : ℝ :=
  ((2 : ℝ) ^ (K - 1))⁻¹ * (Nat.choose (K - 1) ((K - 1) / 2) : ℝ)

/-- Conjecture 2, Eq. (32), including attainment of the claimed separable bound. -/
def wishpool_target_prop : Prop :=
  ∀ K : ℕ, Odd K → 7 ≤ K →
    IsGreatest (HuynhVuPrecession.scores K) (1 / 2 * (1 + HuynhVuPrecession.c K * (K - 1 : ℕ) / (K + 1 : ℕ)))
