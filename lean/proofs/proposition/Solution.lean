-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.PrincipalNilGraph

open D5.S3.QuadraticForms.EvolutionAlgebras

private theorem ordinaryPower_agrees {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (m : ℕ) :
    Q15.ordinaryPower μ m = NilpotencySpectrumRefutation.ordinaryPower μ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | (_ | n)
    · simp [Q15.ordinaryPower, NilpotencySpectrumRefutation.ordinaryPower]
    · simp [Q15.ordinaryPower, NilpotencySpectrumRefutation.ordinaryPower]
    · rw [Q15.ordinaryPower, NilpotencySpectrumRefutation.ordinaryPower]
      congr 1
      funext i
      rw [ih _ (by have := i.isLt; omega), ih _ (by omega)]
      rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro K V ι _ _ _ μ b offDiag _ h
  obtain ⟨n, hn⟩ := h
  have hnext : ∀ x, PrincipalNilGraph.principalIter μ x (n + 1) = 0 := by
    intro x
    change (fun y => μ y x)^[n + 1] x = 0
    rw [Function.iterate_succ_apply']
    change μ (Q15.principalIter μ x n) x = 0
    rw [hn x, map_zero, LinearMap.zero_apply]
  refine ⟨2 ^ n + 1, Nat.succ_pos _, ?_⟩
  rw [ordinaryPower_agrees]
  have hb := PrincipalNilGraph.ordinaryPower_eq_bot_of_bounded_principal μ b offDiag
    (n + 2) (by omega) (by simpa using hnext)
  simpa using hb
