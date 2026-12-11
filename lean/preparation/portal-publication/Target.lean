import Mathlib

open Matrix ComplexOrder

-- Source (Section 1): $\Ree X=(X+X^*)/2$.
noncomputable def reMat {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (X + Xᴴ)

-- Source (Section 1): $|X|=(X^*X)^{1/2}$; `IsModulus X P` says `P` is the (unique)
-- positive semidefinite square root of `Xᴴ * X`, i.e. `P = |X|`.
def IsModulus {ι : Type} [Fintype ι] (X P : Matrix ι ι ℂ) : Prop :=
  P.PosSemidef ∧ P * P = Xᴴ * X

-- Source (Lemma 1): $m(X)$ = number of distinct positive singular values of `X`,
-- i.e. the number of distinct positive eigenvalues of `P = |X|` (with $m(0)=0$).
noncomputable def distinctPosSV {ι : Type} [Fintype ι] (P : Matrix ι ι ℂ) : ℕ :=
  Set.ncard {s : ℝ | 0 < s ∧ ∃ v : ι → ℂ, v ≠ 0 ∧ P *ᵥ v = (s : ℂ) • v}

-- Lemma 1: for accretive `X` (Re X ≥ 0),
-- 0 ≤ Re X ≤ m(X)|X| ≤ rank(X)|X| ≤ n|X| in the Loewner order.
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (X P : Matrix (Fin n) (Fin n) ℂ),
    (reMat X).PosSemidef → IsModulus X P →
      (reMat X).PosSemidef ∧
      (((distinctPosSV P : ℝ) : ℂ) • P - reMat X).PosSemidef ∧
      (((X.rank : ℝ) : ℂ) • P - ((distinctPosSV P : ℝ) : ℂ) • P).PosSemidef ∧
      (((n : ℝ) : ℂ) • P - ((X.rank : ℝ) : ℂ) • P).PosSemidef
