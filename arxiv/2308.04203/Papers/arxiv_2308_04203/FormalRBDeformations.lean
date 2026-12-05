module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitheou, Sylvain Attan, Kinvi
   Kangni, "Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras",
   arXiv:2308.04203, https://arxiv.org/abs/2308.04203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04203.FormalDeformations

/-!
# Formal Deformations of Relative Rota-Baxter Operators

Formalization of Subsection 5.4 of Jules Anithéou, Sylvain Attan, and Kinvi Kangni,
*Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203`):
one-parameter formal deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan
algebras, the `0`-derivation property of the linear term, and the induced formal deformation of
the associated Hom-Jacobi-Jordan algebra.
-/

@[expose] public section

namespace Papers.arxiv_2308_04203

private def sumRange2 {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) : M :=
  ∑ i ∈ Finset.range (n + 1), F i (n - i)

private theorem sumRange2_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    sumRange2 n F = sumRange2 n (fun i j ↦ F j i) := by
  simp only [sumRange2]
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Nat.sub_sub_self (by omega)]

section FormalRBDeformation

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {H : HomAlgebra K A} {M : HomModule K V} {ρ : HomAlgebra.LeftAction H M} {T : V →ₗ[K] A}

/-- A **formal deformation** `T_t = ∑_{i ≥ 0} T_i t^i` of a relative Rota-Baxter operator
`T : V →ₗ[K] A` on `H` with respect to `(V, ρ, φ)` (Definition 5.26). -/
structure FormalRBDeformation (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A) where
  /-- The degree-`i` linear coefficient operator `T_i : V → A`. -/
  op : ℕ → V →ₗ[K] A
  op_zero : op 0 = T
  comm_twist' : ∀ i : ℕ, (op i).comp M.twist = H.twist.comp (op i)
  rb_deform_eq' : ∀ (s : ℕ) (u v : V),
    ∑ i ∈ Finset.range (s + 1), H.mul (op i u) (op (s - i) v) =
      ∑ i ∈ Finset.range (s + 1), op i (ρ.act (op (s - i) u) v + ρ.act (op (s - i) v) u)

/-- A formal deformation `T_t` has order `k` if `T_i = 0` for all `i > k` (Remark 5.27). -/
def FormalRBDeformation.isOrder (Tseq : FormalRBDeformation H M ρ T) (k : ℕ) : Prop :=
  ∀ i > k, Tseq.op i = 0

/-- An infinitesimal deformation of a relative Rota-Baxter operator is a formal deformation of
order `1`. -/
def FormalRBDeformation.isInfinitesimal (Tseq : FormalRBDeformation H M ρ T) : Prop :=
  Tseq.isOrder 1

/-- The degree-`0` term `T_0` of a formal deformation is a relative Rota-Baxter operator. -/
theorem FormalRBDeformation.zero_isRelRotaBaxter (Tseq : FormalRBDeformation H M ρ T) :
    IsRelRotaBaxter H M ρ (Tseq.op 0) where
  comp_twist := Tseq.comm_twist' 0
  mul_apply u v := by simpa using Tseq.rb_deform_eq' 0 u v

/-- The linear term `T_1` of a formal deformation of a relative Rota-Baxter operator `T` is a
`0`-derivation of `(V, *_T, φ)` with values in the induced representation `(A, ρ_T, α)`. -/
theorem FormalRBDeformation.first_isRepDerivation [H.IsCommutative]
    (Tseq : FormalRBDeformation H M ρ T) (hT : IsRelRotaBaxter H M ρ T) :
    IsRepAlphaPowDerivation (rbInducedHomAlgebra H M ρ T hT) H.toHomModule
      (rbInducedRep H M ρ T hT) 0 (Tseq.op 1) where
  comp_twist := Tseq.comm_twist' 1
  map_mul u v := by
    have h1 := Tseq.rb_deform_eq' 1 u v
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Tseq.op_zero] at h1
    simp only [rbInducedHomAlgebra_mul_apply, HomModule.twistPow_zero, LinearMap.id_coe,
      id_eq, rbInducedRep_apply]
    rw [HomAlgebra.IsCommutative.mul_comm (Tseq.op 1 u) (T v)] at h1
    calc Tseq.op 1 (ρ.act (T u) v + ρ.act (T v) u)
        = (H.mul (T u) (Tseq.op 1 v) + H.mul (T v) (Tseq.op 1 u)) -
            T (ρ.act (Tseq.op 1 u) v + ρ.act (Tseq.op 1 v) u) := by rw [h1]; abel
      _ = (H.mul (T u) (Tseq.op 1 v) - T (ρ.act (Tseq.op 1 v) u)) +
            (H.mul (T v) (Tseq.op 1 u) - T (ρ.act (Tseq.op 1 u) v)) := by simp only [map_add]; abel

/-- A formal deformation `T_t = ∑_{i ≥ 0} T_i t^i` of a relative Rota-Baxter operator `T`
induces a formal deformation `μ_{T_t}` of the induced Hom-Jacobi-Jordan algebra `(V, *_T, φ)`
(Proposition 5.28). -/
def FormalRBDeformation.toInducedAlgDeformation
    [IsHomJacobiJordanRep H M ρ] (Tseq : FormalRBDeformation H M ρ T)
    (hT : IsRelRotaBaxter H M ρ T) :
    FormalAlgDeformation (rbInducedHomAlgebra H M ρ T hT) where
  mul i := LinearMap.mk₂ K (fun u v ↦ ρ.act (Tseq.op i u) v + ρ.act (Tseq.op i v) u)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
  mul_zero := by ext u v; simp [Tseq.op_zero]
  map_twist' i u v := by
    have hc1 := DFunLike.congr_fun (Tseq.comm_twist' i) u
    have hc2 := DFunLike.congr_fun (Tseq.comm_twist' i) v
    simp only [LinearMap.comp_apply] at hc1 hc2
    simp only [LinearMap.mk₂_apply, rbInducedHomAlgebra_twist, map_add, ρ.map_twist, hc1, hc2]
  mul_comm' _ _ _ := add_comm _ _
  deform_eq' s u v w := by
    simp only [LinearMap.mk₂_apply, rbInducedHomAlgebra_twist]
    let Q := fun a b c i ↦ ρ.act (H.mul (Tseq.op i a) (Tseq.op (s - i) b)) (M.twist c) +
      ρ.act (H.twist (Tseq.op i c)) (ρ.act (Tseq.op (s - i) a) b) +
      ρ.act (H.twist (Tseq.op i c)) (ρ.act (Tseq.op (s - i) b) a)
    let R := fun i k ↦ ρ.act (H.twist (Tseq.op i w)) (ρ.act (Tseq.op k v) u) +
      ρ.act (H.twist (Tseq.op i u)) (ρ.act (Tseq.op k w) v) +
      ρ.act (H.twist (Tseq.op i v)) (ρ.act (Tseq.op k u) w)
    have hact_sum : ∀ (f : ℕ → A) (z : V),
        (∑ i ∈ Finset.range (s + 1), ρ.act (f i) z) = ρ.act (∑ i ∈ Finset.range (s + 1), f i) z :=
      fun _ _ ↦ by simp [LinearMap.sum_apply]
    have hsplit : ∀ a b c : V, (∑ i ∈ Finset.range (s + 1),
          (ρ.act (Tseq.op i (ρ.act (Tseq.op (s - i) a) b + ρ.act (Tseq.op (s - i) b) a))
              (M.twist c) + ρ.act (Tseq.op i (M.twist c))
              (ρ.act (Tseq.op (s - i) a) b + ρ.act (Tseq.op (s - i) b) a))) =
        ∑ i ∈ Finset.range (s + 1), Q a b c i := fun a b c ↦ by
      rw [Finset.sum_add_distrib, hact_sum, ← Tseq.rb_deform_eq' s a b, ← hact_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := DFunLike.congr_fun (Tseq.comm_twist' i) c
      simp only [LinearMap.comp_apply] at hc; simp only [Q, hc, map_add]; abel
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsplit u v w, hsplit v w u, hsplit w u v,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ i : ℕ, Q u v w i + Q v w u i + Q w u v i = R i (s - i) - R (s - i) i := fun i ↦ by
      simp only [Q, R, IsHomJacobiJordanRep.mul_twist_apply]; abel
    simp only [hpt, Finset.sum_sub_distrib]
    change sumRange2 s R - sumRange2 s (fun i k ↦ R k i) = 0; rw [sumRange2_swap s, sub_self]

end FormalRBDeformation

end Papers.arxiv_2308_04203
