import Mathlib

/-!
Question 15, second clause, arXiv:2610.22248v1, §2.2.2, p. 22.
Power definitions adapted from trureturing, Apache-2.0, revision
5946c2135a8058501e3e5253290a7f766ae1443c, PrincipalNilGraph.lean and
NilpotencySpectrumRefutation.lean.
-/

universe u v w

/-- The principal power with exponent n+1; at n=0 the value is x. -/
def Q15.principalIter {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (x : V) (n : ℕ) : V :=
  (fun y => μ y x)^[n] x

/-- A finite set generates V if every multiplication-closed linear subspace
    containing it is all of V. -/
def Q15.FinitelyGenerated {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  ∃ S : Finset V, ∀ U : Submodule K V,
    (∀ x ∈ S, x ∈ U) → (∀ x ∈ U, ∀ y ∈ U, μ x y ∈ U) → U = ⊤

/-- The linear span of products with one factor from each subspace. -/
def Q15.productSpace {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (U W : Submodule K V) : Submodule K V :=
  Submodule.span K {z | ∃ x ∈ U, ∃ y ∈ W, μ x y = z}

/-- Ordinary lower powers include every positive split.
    Degree zero is defined only for recursion and is excluded from nilpotence. -/
def Q15.ordinaryPower {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : ℕ → Submodule K V
  | 0 => ⊥
  | 1 => ⊤
  | n + 2 => ⨆ i : Fin (n + 1), Q15.productSpace μ
      (Q15.ordinaryPower μ (i.val + 1)) (Q15.ordinaryPower μ (n + 1 - i.val))
termination_by n => n

def wishpool_target_prop : Prop :=
  ∀ (K : Type u) (V : Type v) (ι : Type w)
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (b : Module.Basis ι K V),
    (∀ i j, i ≠ j → μ (b i) (b j) = 0) →
    Q15.FinitelyGenerated μ →
    (∃ n : ℕ, ∀ x, Q15.principalIter μ x n = 0) →
    ∃ m : ℕ, 0 < m ∧ Q15.ordinaryPower μ m = ⊥
