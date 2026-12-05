module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12966.Defs
public import Papers.arxiv_2310_12966.FlatConnection
public import Papers.arxiv_2310_12966.FlatCommutator
public import Papers.arxiv_2310_12966.FlatNormalForm
public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Structural Decomposition of Flat Lie Algebras (Theorem 2.1)

This module proves **Theorem 2.1** (`prop_flat_decomposition`), abelian and low-dimensional
structural properties (`isFlatLieAlgebra_of_abelian`,
`three_le_finrank_of_isFlatLieAlgebra_of_not_abelian`), and coordinate-free consequences
(`flat_unimodular`, `flat_twoStepSolvable`, `flat_nilradical_eq_center_sup_comm`,
`mem_nilradical_flatLieAlgebra_iff`) from Section 2.1 of Amine Bahayou, *Bialgebra Structures on
Flat Lie Algebras and Their Poisson-Lie Groups* (`arXiv:2310.12966v2`):

* Orthogonal decomposition `L = \mathfrak{s} \oplus \mathfrak{z} \oplus [L, L]`,
* Abelianity of `\mathfrak{s}`, `\mathfrak{z}`, and `[L, L]`,
* Even dimensionality of `[L, L]`,
* Containment `\mathfrak{z}(L) \le [L, L]^\perp`,
* Identity `ad_x = \nabla_x` for all `x \in \mathfrak{s} \oplus \mathfrak{z}`,
* Flatness with `∇ = 0` of every inner-product abelian Lie algebra and minimal dimension `3` of
  non-abelian flat Lie algebras,
* Coordinate-free unimodularity (`tr(ad_x) = 0`), `2`-step solvability, and nilradical
  `\mathfrak{z}(L) \oplus [L, L]`.

(Levi-Civita connection identities and Milnor's commutator theorem are proved in
`Papers.arxiv_2310_12966.FlatCommutator`, and normal-form properties are proved in
`Papers.arxiv_2310_12966.FlatNormalForm`.)

## Main results

* `Papers.arxiv_2310_12966.prop_flat_decomposition`, `Papers.arxiv_2310_12966.thm_milnor`.
* `Papers.arxiv_2310_12966.isFlatLieAlgebra_of_abelian`,
  `Papers.arxiv_2310_12966.three_le_finrank_of_isFlatLieAlgebra_of_not_abelian`.
* `Papers.arxiv_2310_12966.flat_unimodular`,
  `Papers.arxiv_2310_12966.flat_twoStepSolvable`,
  `Papers.arxiv_2310_12966.flat_nilradical_eq_center_sup_comm`,
  `Papers.arxiv_2310_12966.mem_nilradical_flatLieAlgebra_iff`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.1, Theorem 2.1 (`thm:milnor`).
-/

public section

namespace Papers.arxiv_2310_12966

section FlatDecomposition

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- **Theorem 2.1** (`thm:milnor`, `eq:milnor` of `arXiv:2310.12966v2`): a flat metric Lie algebra
`(L, g)` decomposes orthogonally as `L = s ⊕ z ⊕ [L, L]`, where `z = z(L) ≤ [L, L]^\perp` is the
center of `L`, `s` and `[L, L]` are abelian Lie subalgebras, `dim [L, L]` is even, and
`ad_x = ∇_x` for all `x ∈ s ⊕ z`. -/
theorem prop_flat_decomposition {g : LinearMap.BilinForm ℝ L} (hflat : IsFlatLieAlgebra g) :
    let comm : Submodule ℝ L :=
      (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L).toSubmodule
    let zSub : Submodule ℝ L := (LieAlgebra.center ℝ L).toSubmodule
    let sSub : Submodule ℝ L := zSub.orthogonalBilin g ⊓ comm.orthogonalBilin g
    (sSub ⊔ zSub ⊔ comm = ⊤) ∧
      (∀ x ∈ sSub, ∀ y ∈ zSub, g x y = 0) ∧
      (∀ x ∈ sSub, ∀ y ∈ comm, g x y = 0) ∧
      (∀ x ∈ zSub, ∀ y ∈ comm, g x y = 0) ∧
      (∀ s ∈ sSub, ∀ z ∈ zSub, ∀ c ∈ comm, s + z + c = 0 → s = 0 ∧ z = 0 ∧ c = 0) ∧
      (∀ x ∈ sSub, ∀ y ∈ sSub, ⁅x, y⁆ = 0) ∧
      (∀ x ∈ zSub, ∀ y ∈ zSub, ⁅x, y⁆ = 0) ∧
      (∀ x ∈ comm, ∀ y ∈ comm, ⁅x, y⁆ = 0) ∧
      Even (Module.finrank ℝ comm) ∧
      (zSub ≤ comm.orthogonalBilin g) ∧
      (∃ hg : g.Nondegenerate, ∀ x ∈ sSub ⊔ zSub, ∀ y : L, ⁅x, y⁆ = leviCivitaConn g hg x y) := by
  intro comm zSub sSub
  obtain ⟨hs, hp, hg, hcurv⟩ := (isFlatLieAlgebra_iff_curvature_zero g).mp hflat
  obtain ⟨n, e, he⟩ := exists_orthonormal_basis_of_isSymm_of_posDef hs hp
  let U : Submodule ℝ L := comm.orthogonalBilin g
  have horth_comm : ∀ u ∈ U, ∀ x y : L, g ⁅x, y⁆ u = 0 := by
    intro u hu x y
    have hmem : ⁅x, y⁆ ∈ comm := LieSubmodule.lie_mem_lie trivial trivial
    exact hu ⁅x, y⁆ hmem
  have hU_abel : ∀ u ∈ U, ∀ v ∈ U, ⁅u, v⁆ = 0 := by
    intro u hu v hv
    rw [← leviCivitaConn_torsionFree hg u v,
      leviCivitaConn_apply_of_mem_orth hflat hg v (horth_comm v hv) u,
      leviCivitaConn_apply_of_mem_orth hflat hg u (horth_comm u hu) v, sub_self]
  have hcomm_ind : ∀ (P : L → Prop),
      (∀ a b : L, P ⁅a, b⁆) → P 0 →
      (∀ x y : L, P x → P y → P (x + y)) →
      (∀ (r : ℝ) (x : L), P x → P (r • x)) →
      ∀ y ∈ comm, P y := by
    intro P hbr h0 hadd hsmul y hy
    have hy' : y ∈ (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L) := hy
    refine LieSubmodule.lieSpan_induction ℝ L (p := fun x _ ↦ P x) ?_ h0
      (fun x y _ _ hx hy ↦ hadd x y hx hy) (fun r x _ hx ↦ hsmul r x hx)
      (fun x z _ _ ↦ hbr x z) hy'
    intro z hz
    obtain ⟨a, b, rfl⟩ := hz
    exact hbr a b
  have hH := mean_curvature_sum_eq_zero hflat hs hp hg e he
  have hz_le_U : zSub ≤ U := by
    intro z hz
    have hz_cent : ∀ w : L, ⁅z, w⁆ = 0 := fun w ↦ by
      have hw : ⁅w, z⁆ = 0 := hz w
      rw [← neg_zero, ← hw, ← lie_skew w z, neg_neg]
    have hnorm_z :
        ∑ i : Fin n, g (leviCivitaConn g hg (e i) z) (leviCivitaConn g hg (e i) z) = 0 := by
      have hcurv_sum : ∑ i : Fin n,
          g (leviCivitaConn g hg ⁅z, e i⁆ (e i) -
            (leviCivitaConn g hg z (leviCivitaConn g hg (e i) (e i)) -
              leviCivitaConn g hg (e i) (leviCivitaConn g hg z (e i)))) z = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hcurv z (e i) (e i), map_zero, LinearMap.zero_apply]
      have h1 : ∑ i : Fin n, g (leviCivitaConn g hg ⁅z, e i⁆ (e i)) z = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hz_cent (e i), map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      have h2 : ∑ i : Fin n, g (leviCivitaConn g hg z (leviCivitaConn g hg (e i) (e i))) z = 0 := by
        have hsum : ∑ i : Fin n, leviCivitaConn g hg z (leviCivitaConn g hg (e i) (e i)) = 0 := by
          rw [← map_sum, hH, map_zero]
        have hsum' : g (∑ i : Fin n, leviCivitaConn g hg z (leviCivitaConn g hg (e i) (e i))) z =
            0 := by rw [hsum, map_zero, LinearMap.zero_apply]
        simpa only [map_sum, LinearMap.sum_apply] using hsum'
      have h3 : ∑ i : Fin n, g (leviCivitaConn g hg (e i) (leviCivitaConn g hg z (e i))) z =
          -∑ i : Fin n, g (leviCivitaConn g hg (e i) z) (leviCivitaConn g hg (e i) z) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomm_ze : leviCivitaConn g hg z (e i) = leviCivitaConn g hg (e i) z := by
          have ht := leviCivitaConn_torsionFree hg z (e i)
          rw [hz_cent (e i)] at ht
          exact sub_eq_zero.mp ht
        rw [hcomm_ze, leviCivitaConn_skew hg (e i) (leviCivitaConn g hg (e i) z) z,
          hs.eq (leviCivitaConn g hg (e i) z) (leviCivitaConn g hg (e i) z)]
      simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib, h1, h2, h3] at hcurv_sum
      linarith
    have hnonneg_z : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ g (leviCivitaConn g hg (e i) z) (leviCivitaConn g hg (e i) z) := by
      intro i _
      by_cases h0 : leviCivitaConn g hg (e i) z = 0
      · simp [h0]
      · exact le_of_lt (hp _ h0)
    have hnab_z : ∀ x : L, leviCivitaConn g hg x z = 0 := by
      have hbas : ∀ i : Fin n, leviCivitaConn g hg (e i) z = 0 := by
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_z).mp hnorm_z i (Finset.mem_univ i)
        by_contra hne
        exact (hp _ hne).ne' hi
      have hlin : LinearMap.flip (leviCivitaConn g hg) z = 0 := e.ext hbas
      exact fun x ↦ congrArg (fun f : L →ₗ[ℝ] L ↦ f x) hlin
    intro w hw
    refine hcomm_ind (fun y ↦ g y z = 0) ?_ (by simp)
      (fun x y hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
      (fun r x hx ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero])
      w hw
    intro a b
    have hk := leviCivitaConn_apply_inner hg a z b
    have haz : ⁅a, z⁆ = 0 := hz a
    have hbz : ⁅b, z⁆ = 0 := hz b
    have hba : g ⁅b, a⁆ z = -g ⁅a, b⁆ z := by
      rw [← lie_skew a b, map_neg, LinearMap.neg_apply, neg_neg]
    simp only [hnab_z a, map_zero, LinearMap.zero_apply, mul_zero, haz, hbz, hba] at hk
    linarith
  have hsup_s_z : sSub ⊔ zSub = U := by
    refine le_antisymm (sup_le inf_le_right hz_le_U) ?_
    intro u hu
    obtain ⟨z, hz, s, hs_orth, hzs⟩ := exists_orth_decomp_of_isSymm_of_posDef hs hp zSub u
    have hsU : s ∈ U := by
      have : s = u - z := eq_sub_of_add_eq' hzs.symm
      rw [this]
      exact U.sub_mem hu (hz_le_U hz)
    have hs_sSub : s ∈ sSub := ⟨hs_orth, hsU⟩
    rw [hzs, add_comm]
    exact Submodule.add_mem_sup hs_sSub hz
  have hsup_all : sSub ⊔ zSub ⊔ comm = ⊤ := by
    rw [hsup_s_z, eq_top_iff]
    intro w _
    obtain ⟨c, hc, u, hu, hcu⟩ := exists_orth_decomp_of_isSymm_of_posDef hs hp comm w
    rw [hcu, add_comm]
    exact Submodule.add_mem_sup hu hc
  have hcomm_abel := flat_comm_abelian hflat hs hp hg
  have hcomm_even : Even (Module.finrank ℝ comm) := by
    let coreC : InnerProductSpace.Core ℝ comm :=
      { inner := fun x y ↦ g x.1 y.1
        conj_inner_symm := fun x y ↦ by simpa using hs.eq y.1 x.1
        re_inner_nonneg := fun x ↦ by
          by_cases hx : x = 0
          · simp [hx]
          · exact le_of_lt (hp x.1 (fun h0 ↦ hx (Subtype.ext h0)))
        definite := fun x h ↦ by
          by_contra hx
          exact (hp x.1 (fun h0 ↦ hx (Subtype.ext h0))).ne' h
        add_left := fun x y z ↦ by simp
        smul_left := fun x y r ↦ by simp }
    let instNC : NormedAddCommGroup comm := coreC.toNormedAddCommGroup
    let instIC : InnerProductSpace ℝ comm := InnerProductSpace.ofCore coreC.toCore
    obtain ⟨r, bS, hbS⟩ := exists_submodule_orthonormal_basis hs hp sSub
    let A : Fin r → comm →ₗ[ℝ] comm := fun i ↦
      { toFun := fun c ↦ ⟨⁅(bS i : L), c.1⁆, LieSubmodule.lie_mem_lie trivial trivial⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (lie_add _ _ _)
        map_smul' := fun r₀ c ↦ Subtype.ext (lie_smul _ _ _) }
    have hA_skew : ∀ (i : Fin r) (x y : comm),
        @inner ℝ comm _ (A i x) y = -@inner ℝ comm _ x (A i y) := by
      intro i x y
      change g ⁅(bS i : L), x.1⁆ y.1 = -g x.1 ⁅(bS i : L), y.1⁆
      have hbi_U : (bS i : L) ∈ U := (bS i).2.2
      rw [leviCivitaConn_of_mem_orth_left hflat hg (bS i : L) (horth_comm (bS i : L) hbi_U) x.1,
        leviCivitaConn_of_mem_orth_left hflat hg (bS i : L) (horth_comm (bS i : L) hbi_U) y.1,
        leviCivitaConn_skew hg (bS i : L) x.1 y.1, hs.eq (leviCivitaConn g hg (bS i : L) y.1) x.1]
    have hA_comm : ∀ i j : Fin r, A i ∘ₗ A j = A j ∘ₗ A i := by
      intro i j; ext c
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
      have hjac := leibniz_lie (bS i : L) (bS j : L) c.1
      have h0 : ⁅(bS i : L), (bS j : L)⁆ = 0 := hU_abel _ (bS i).2.2 _ (bS j).2.2
      rw [h0, zero_lie, zero_add] at hjac
      exact hjac
    have hA_ker : ∀ c : comm, (∀ i : Fin r, A i c = 0) → c = 0 := by
      intro c hc
      have hs_ann : ∀ s ∈ sSub, ⁅s, c.1⁆ = 0 := by
        intro s hs_m
        have hs_eq : s = ∑ i : Fin r, bS.repr ⟨s, hs_m⟩ i • (bS i : L) := by
          conv_lhs => change ((⟨s, hs_m⟩ : sSub) : L); rw [← bS.sum_repr ⟨s, hs_m⟩]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [hs_eq, sum_lie]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hci : ⁅(bS i : L), c.1⁆ = 0 := congrArg Subtype.val (hc i)
        rw [smul_lie, hci, smul_zero]
      have hall_ann : ∀ x : L, ⁅x, c.1⁆ = 0 := by
        intro x
        have hx_mem : x ∈ sSub ⊔ zSub ⊔ comm := by rw [hsup_all]; trivial
        rw [Submodule.mem_sup] at hx_mem
        rcases hx_mem with ⟨sz, hsz, c', hc', rfl⟩
        rw [Submodule.mem_sup] at hsz
        rcases hsz with ⟨s, hs_m, z, hz_m, rfl⟩
        have hzc : ⁅z, c.1⁆ = 0 := by rw [← lie_skew z c.1, hz_m c.1, neg_zero]
        rw [add_lie, add_lie, hs_ann s hs_m, hzc, hcomm_abel c' hc' c.1 c.2,
          add_zero, add_zero]
      have hc_z : c.1 ∈ zSub := hall_ann
      have hc_g0 : g c.1 c.1 = 0 := hs.eq c.1 c.1 ▸ hz_le_U hc_z c.1 c.2
      apply Subtype.ext
      by_contra hne
      exact (hp c.1 hne).ne' hc_g0
    obtain ⟨coeff, hcomb_inj⟩ :=
      exists_linearComb_injective_of_commuting_skewAdjoint r A hA_skew hA_comm hA_ker
    let B : comm →ₗ[ℝ] comm := ∑ i : Fin r, coeff i • A i
    have hB_skew : ∀ x y : comm, @inner ℝ comm _ (B x) y = -@inner ℝ comm _ x (B y) := by
      intro x y
      simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, hA_skew, mul_neg, Finset.sum_neg_distrib]
    exact even_finrank_of_skewAdjoint_injective B hB_skew hcomb_inj
  refine ⟨hsup_all, ?_, ?_, ?_, ?_, ?_, ?_, hcomm_abel, hcomm_even, hz_le_U, hg, ?_⟩
  · intro x hx y hy
    exact hs.eq y x ▸ hx.1 y hy
  · intro x hx y hy
    exact hs.eq y x ▸ hx.2 y hy
  · intro x hx y hy
    exact hs.eq y x ▸ hz_le_U hx y hy
  · intro s hs_m z hz_m c hc_m heq
    have hsz : g s z = 0 := hs.eq z s ▸ hs_m.1 z hz_m
    have hsc : g s c = 0 := hs.eq c s ▸ hs_m.2 c hc_m
    have hzc : g z c = 0 := hs.eq c z ▸ hz_le_U hz_m c hc_m
    have hzs : g z s = 0 := hs.eq s z ▸ hsz
    have hcs : g c s = 0 := hs.eq s c ▸ hsc
    have hcz : g c z = 0 := hs.eq z c ▸ hzc
    have htot : g (s + z + c) (s + z + c) = 0 := by rw [heq]; simp
    simp only [map_add, LinearMap.add_apply, hsz, hsc, hzc, hzs, hcs, hcz, add_zero, zero_add]
      at htot
    have hnonneg_g : ∀ v : L, 0 ≤ g v v := fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      · exact le_of_lt (hp v hv)
    have hs0 : g s s = 0 := by linarith [hnonneg_g s, hnonneg_g z, hnonneg_g c]
    have hz0 : g z z = 0 := by linarith [hnonneg_g s, hnonneg_g z, hnonneg_g c]
    have hc0 : g c c = 0 := by linarith [hnonneg_g s, hnonneg_g z, hnonneg_g c]
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; exact (hp s h).ne' hs0
    · by_contra h; exact (hp z h).ne' hz0
    · by_contra h; exact (hp c h).ne' hc0
  · intro x hx y hy
    exact hU_abel x hx.2 y hy.2
  · intro x hx y hy
    exact hU_abel x (hz_le_U hx) y (hz_le_U hy)
  · intro x hx y
    rw [hsup_s_z] at hx
    exact leviCivitaConn_of_mem_orth_left hflat hg x (horth_comm x hx) y

/-- **Theorem 2.1** (Milnor, `thm:milnor`, `eq:milnor`, `manuscript.tex:164–175`):
every flat metric Lie algebra `(L, g)` admits an orthogonal decomposition `L = s ⊕ z ⊕ u` where
(i) `s` is an abelian subalgebra and `z` is the center of `L`,
(ii) `u = [L, L]` is an even-dimensional abelian ideal (hence `L` is two-step solvable), and
(iii) for each `s ∈ s`, `ad_s|_u ∈ so(u)` (skew-symmetric for `g`) and these endomorphisms commute
pairwise. -/
theorem thm_milnor {g : LinearMap.BilinForm ℝ L} (hflat : IsFlatLieAlgebra g) :
    let comm : Submodule ℝ L :=
      (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L).toSubmodule
    let zSub : Submodule ℝ L := (LieAlgebra.center ℝ L).toSubmodule
    let sSub : Submodule ℝ L := zSub.orthogonalBilin g ⊓ comm.orthogonalBilin g
    (sSub ⊔ zSub ⊔ comm = ⊤) ∧
      (∀ x ∈ sSub, ∀ y ∈ zSub, g x y = 0) ∧
      (∀ x ∈ sSub, ∀ y ∈ comm, g x y = 0) ∧
      (∀ x ∈ zSub, ∀ y ∈ comm, g x y = 0) ∧
      (∀ s ∈ sSub, ∀ z ∈ zSub, ∀ c ∈ comm, s + z + c = 0 → s = 0 ∧ z = 0 ∧ c = 0) ∧
      (∀ x ∈ sSub, ∀ y ∈ sSub, ⁅x, y⁆ = 0) ∧
      (∀ x ∈ comm, ∀ y ∈ comm, ⁅x, y⁆ = 0) ∧
      Even (Module.finrank ℝ comm) ∧
      (∀ s ∈ sSub, ∀ u ∈ comm, ∀ v ∈ comm, g ⁅s, u⁆ v = -g u ⁅s, v⁆) ∧
      (∀ s₁ ∈ sSub, ∀ s₂ ∈ sSub, ∀ u ∈ comm, ⁅s₁, ⁅s₂, u⁆⁆ = ⁅s₂, ⁅s₁, u⁆⁆) := by
  intro comm zSub sSub
  obtain ⟨hsup, hsz, hsc, hzc, hdir, hs_ab, _, hc_ab, heven, _, hg, hnab⟩ :=
    prop_flat_decomposition hflat
  refine ⟨hsup, hsz, hsc, hzc, hdir, hs_ab, hc_ab, heven, ?_, ?_⟩
  · intro s hs u _ v _
    have hs_symm : g.IsSymm := ((isFlatLieAlgebra_iff_curvature_zero g).mp hflat).1
    have hsu : ⁅s, u⁆ = leviCivitaConn g hg s u := hnab s (Submodule.mem_sup_left hs) u
    have hsv : ⁅s, v⁆ = leviCivitaConn g hg s v := hnab s (Submodule.mem_sup_left hs) v
    rw [hsu, hsv, leviCivitaConn_skew hg s u v, hs_symm.eq]
  · intro s₁ hs₁ s₂ hs₂ u _
    have h12 : ⁅s₁, s₂⁆ = 0 := hs_ab s₁ hs₁ s₂ hs₂
    have hcomm := lie_lie s₁ s₂ u
    rw [h12, zero_lie] at hcomm
    exact sub_eq_zero.mp hcomm.symm

/-- Auxiliary consequence of Section 2.1 (`arXiv:2310.12966v2`, `thm:milnor`): every
finite-dimensional real abelian Lie algebra endowed with a symmetric positive-definite bilinear
form `g` is flat with vanishing Levi-Civita connection `∇ = 0`. -/
theorem isFlatLieAlgebra_of_abelian {g : LinearMap.BilinForm ℝ L}
    (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x) (habel : ∀ x y : L, ⁅x, y⁆ = 0) :
    ∃ hg : g.Nondegenerate, leviCivitaConn g hg = 0 ∧ IsFlatLieAlgebra g := by
  have hg : g.Nondegenerate :=
    ⟨fun u hu ↦ by by_contra hne; exact (hp u hne).ne' (hu u),
     fun u hu ↦ by by_contra hne; exact (hp u hne).ne' (hu u)⟩
  have hnab0 : leviCivitaConn g hg = 0 := by
    ext x y : 2
    apply hg.1; intro z
    have hk := leviCivitaConn_apply_inner hg x y z
    simp only [habel, map_zero, LinearMap.zero_apply, add_zero] at hk
    exact mul_eq_zero.mp hk |>.resolve_left (by norm_num)
  refine ⟨hg, hnab0, ?_⟩
  rw [isFlatLieAlgebra_iff_curvature_zero]
  refine ⟨hs, hp, hg, fun x y z ↦ ?_⟩
  simp [hnab0]

/-- Auxiliary consequence of Theorem 2.1 (`thm:milnor`, `arXiv:2310.12966v2`, Section 2.1): any
non-abelian finite-dimensional flat Lie algebra `(L, g)` has dimension at least `3`
(`3 ≤ Module.finrank ℝ L`). -/
theorem three_le_finrank_of_isFlatLieAlgebra_of_not_abelian {g : LinearMap.BilinForm ℝ L}
    (hflat : IsFlatLieAlgebra g) (hnonabel : ∃ x y : L, ⁅x, y⁆ ≠ 0) :
    3 ≤ Module.finrank ℝ L := by
  obtain ⟨hs, hp, _, _⟩ := (isFlatLieAlgebra_iff_curvature_zero g).mp hflat
  obtain ⟨hsup_all, _, hs_comm, _, _, _, _, hcomm_abel, hcomm_even, _, _⟩ :=
    prop_flat_decomposition hflat
  let comm : Submodule ℝ L :=
    (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L).toSubmodule
  let zSub : Submodule ℝ L := (LieAlgebra.center ℝ L).toSubmodule
  let sSub : Submodule ℝ L := zSub.orthogonalBilin g ⊓ comm.orthogonalBilin g
  obtain ⟨x₀, y₀, hxy₀⟩ := hnonabel
  have hcomm_ne : comm ≠ ⊥ := by
    intro hbot
    have hmem : ⁅x₀, y₀⁆ ∈ comm :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x₀) (LieSubmodule.mem_top y₀)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hxy₀ hmem
  have hcomm_pos : 0 < Module.finrank ℝ comm :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hcomm_ne)
  have hcomm_ge2 : 2 ≤ Module.finrank ℝ comm := by
    have hcomm_even' : Even (Module.finrank ℝ comm) := hcomm_even
    rcases hcomm_even' with ⟨r, hr⟩
    omega
  have hs_ne : sSub ≠ ⊥ := by
    intro hs_bot
    have hx_mem : x₀ ∈ sSub ⊔ zSub ⊔ comm := by rw [hsup_all]; trivial
    have hy_mem : y₀ ∈ sSub ⊔ zSub ⊔ comm := by rw [hsup_all]; trivial
    rw [hs_bot, bot_sup_eq, Submodule.mem_sup] at hx_mem hy_mem
    rcases hx_mem with ⟨z₁, hz₁, c₁, hc₁, rfl⟩
    rcases hy_mem with ⟨z₂, hz₂, c₂, hc₂, rfl⟩
    have hz1_l : ∀ w : L, ⁅z₁, w⁆ = 0 := fun w ↦ by rw [← lie_skew z₁ w, hz₁ w, neg_zero]
    have hbr : ⁅z₁ + c₁, z₂ + c₂⁆ = 0 := by
      rw [add_lie, lie_add, lie_add, hz1_l z₂, hz1_l c₂, hz₂ c₁, hcomm_abel c₁ hc₁ c₂ hc₂,
        add_zero, add_zero]
    exact hxy₀ hbr
  have hs_pos : 1 ≤ Module.finrank ℝ sSub :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hs_ne)
  have hinf_bot : sSub ⊓ comm = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u ⟨hu_s, hu_c⟩
    have h0 : g u u = 0 := hs_comm u hu_s u hu_c
    by_contra hne
    exact (hp u hne).ne' h0
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq sSub comm
  rw [hinf_bot, finrank_bot, add_zero] at hdim_sup
  have hle := Submodule.finrank_le (sSub ⊔ comm)
  omega

/-- Auxiliary consequence of Theorem 2.1 (`thm:milnor`, `arXiv:2310.12966v2`, Section 2.1): every
finite-dimensional flat Lie algebra `(L, g)` is `2`-step solvable (`[[a, b], [c, d]] = 0` for all
`a, b, c, d ∈ L`). -/
theorem flat_twoStepSolvable {g : LinearMap.BilinForm ℝ L} (hflat : IsFlatLieAlgebra g)
    (a b c d : L) :
    ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0 := by
  obtain ⟨_, _, _, _, _, _, _, hcomm_abel, _, _, _⟩ := prop_flat_decomposition hflat
  exact hcomm_abel ⁅a, b⁆
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b))
    ⁅c, d⁆
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top c) (LieSubmodule.mem_top d))

/-- Auxiliary consequence of Theorem 2.1 (`thm:milnor`, `arXiv:2310.12966v2`, Section 2.1): every
finite-dimensional flat Lie algebra `(L, g)` is unimodular (`\mathrm{tr}(\mathrm{ad}_x) = 0` for
all `x ∈ L`). -/
theorem flat_unimodular {g : LinearMap.BilinForm ℝ L} (hflat : IsFlatLieAlgebra g) (x : L) :
    LinearMap.trace ℝ L (LieAlgebra.ad ℝ L x) = 0 := by
  obtain ⟨hs, hp, hg, _⟩ := (isFlatLieAlgebra_iff_curvature_zero g).mp hflat
  obtain ⟨n, e, he⟩ := exists_orthonormal_basis_of_isSymm_of_posDef hs hp
  have hrepr : ∀ (v : L) (i : Fin n), e.repr v i = g v (e i) := by
    intro v i
    conv_rhs => rw [← e.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LieAlgebra.ad_apply, hrepr]
  have hH := mean_curvature_sum_eq_zero hflat hs hp hg e he
  have hsum0 : ∑ i : Fin n, g (leviCivitaConn g hg (e i) (e i)) x = 0 := by
    have h0 : g (∑ i : Fin n, leviCivitaConn g hg (e i) (e i)) x = 0 := by
      rw [hH, map_zero, LinearMap.zero_apply]
    simpa only [map_sum, LinearMap.sum_apply] using h0
  have hterm : ∀ i : Fin n, g ⁅x, e i⁆ (e i) = g (leviCivitaConn g hg (e i) (e i)) x := by
    intro i
    rw [leviCivitaConn_skew hg (e i) (e i) x, ← leviCivitaConn_torsionFree hg x (e i),
      map_sub, LinearMap.sub_apply]
    have hself : g (leviCivitaConn g hg x (e i)) (e i) = 0 := by
      have hsk := leviCivitaConn_skew hg x (e i) (e i)
      linarith
    rw [hself]; ring
  simp_rw [hterm]
  exact hsum0

/-- Auxiliary consequence of Theorem 2.1 (`thm:milnor`, `arXiv:2310.12966v2`, Section 2.1): in any
finite-dimensional flat Lie algebra `(L, g)`, `\mathfrak{z}(L) \sqcup [L, L]` is an abelian (hence
nilpotent) Lie ideal, and every ideal `I : LieIdeal ℝ L` that is nilpotent as a Lie algebra
(`LieRing.IsNilpotent I`) satisfies `I ≤ \mathfrak{z}(L) \sqcup [L, L]`; thus
`\mathfrak{z}(L) \oplus [L, L]` is the nilradical of `L`. -/
theorem flat_nilradical_eq_center_sup_comm {g : LinearMap.BilinForm ℝ L}
    (hflat : IsFlatLieAlgebra g) :
    let nilrad : LieIdeal ℝ L :=
      LieAlgebra.center ℝ L ⊔ ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆
    LieRing.IsNilpotent nilrad ∧
      ∀ I : LieIdeal ℝ L, LieRing.IsNilpotent I → I ≤ nilrad := by
  intro nilrad
  obtain ⟨hs, hp, _, _⟩ := (isFlatLieAlgebra_iff_curvature_zero g).mp hflat
  obtain ⟨hsup_all, hs_z, _, _, _, hs_abel, _, hcomm_abel, _, _, hg, had_nab⟩ :=
    prop_flat_decomposition hflat
  let comm : Submodule ℝ L :=
    (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L).toSubmodule
  let zSub : Submodule ℝ L := (LieAlgebra.center ℝ L).toSubmodule
  let sSub : Submodule ℝ L := zSub.orthogonalBilin g ⊓ comm.orthogonalBilin g
  have hnil_sub : nilrad.toSubmodule = zSub ⊔ comm := rfl
  have hnil_abel : ∀ x ∈ zSub ⊔ comm, ∀ y ∈ zSub ⊔ comm, ⁅x, y⁆ = 0 := by
    intro x hx y hy
    rw [Submodule.mem_sup] at hx hy
    rcases hx with ⟨z₁, hz₁, c₁, hc₁, rfl⟩
    rcases hy with ⟨z₂, hz₂, c₂, hc₂, rfl⟩
    have hz1_l : ∀ w : L, ⁅z₁, w⁆ = 0 := fun w ↦ by rw [← lie_skew z₁ w, hz₁ w, neg_zero]
    rw [add_lie, lie_add, lie_add, hz1_l z₂, hz1_l c₂, hz₂ c₁, hcomm_abel c₁ hc₁ c₂ hc₂,
      add_zero, add_zero]
  have hnil_nilp : LieRing.IsNilpotent nilrad := by
    have : IsLieAbelian nilrad :=
      ⟨fun u v ↦ Subtype.ext (hnil_abel u.1 u.2 v.1 v.2)⟩
    exact inferInstance
  refine ⟨hnil_nilp, fun I hI x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := @LieAlgebra.nilpotent_ad_of_nilpotent_algebra ℝ I _ _ _ hI
  have hx_top : x ∈ sSub ⊔ zSub ⊔ comm := by rw [hsup_all]; trivial
  rw [Submodule.mem_sup] at hx_top
  rcases hx_top with ⟨sz, hsz, c, hc, rfl⟩
  rw [Submodule.mem_sup] at hsz
  rcases hsz with ⟨s, hs_m, z, hz, rfl⟩
  by_cases hs0 : s = 0
  · rw [hs0, zero_add]
    exact Submodule.add_mem_sup hz hc
  · exfalso
    have hex_d0 : ∃ d₀ ∈ comm, ⁅s, d₀⁆ ≠ 0 := by
      by_contra hno
      push Not at hno
      have hs_cent : s ∈ zSub := by
        intro w
        have hw_top : w ∈ sSub ⊔ zSub ⊔ comm := by rw [hsup_all]; trivial
        rw [Submodule.mem_sup] at hw_top
        rcases hw_top with ⟨sz', hsz', c', hc', rfl⟩
        rw [Submodule.mem_sup] at hsz'
        rcases hsz' with ⟨s', hs'_m, z', hz', rfl⟩
        have hz'_l : ⁅z', s⁆ = 0 := by rw [← lie_skew z' s, hz' s, neg_zero]
        have hc'_l : ⁅c', s⁆ = 0 := by rw [← lie_skew c' s, hno c' hc', neg_zero]
        rw [add_lie, add_lie, hs_abel s' hs'_m s hs_m, hz'_l, hc'_l, add_zero, add_zero]
      exact (hp s hs0).ne' (hs_z s hs_m s hs_cent)
    obtain ⟨d₀, hd₀_comm, hd₀_ne⟩ := hex_d0
    have hbr_eq_s : ∀ d ∈ comm, ⁅s + z + c, d⁆ = ⁅s, d⁆ := by
      intro d hd
      have hz_d : ⁅z, d⁆ = 0 := by rw [← lie_skew z d, hz d, neg_zero]
      rw [add_lie, add_lie, hz_d, hcomm_abel c hc d hd, add_zero, add_zero]
    have hs_skew : ∀ u v : L, g ⁅s, u⁆ v = -g u ⁅s, v⁆ := by
      intro u v
      have hs_sz : s ∈ sSub ⊔ zSub := Submodule.mem_sup_left hs_m
      rw [had_nab s hs_sz u, had_nab s hs_sz v, leviCivitaConn_skew hg s u v,
        hs.eq (leviCivitaConn g hg s v) u]
    let d : ℕ → L := fun m ↦ Nat.recOn m d₀ (fun _ prev ↦ ⁅s + z + c, prev⁆)
    have hd_comm : ∀ m : ℕ, d m ∈ comm := by
      intro m; induction m with
      | zero => exact hd₀_comm
      | succ m _ =>
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    have hd_succ : ∀ m : ℕ, d (m + 1) = ⁅s, d m⁆ :=
      fun m ↦ hbr_eq_s (d m) (hd_comm m)
    have hd_ne : ∀ m : ℕ, d (m + 1) ≠ 0 := by
      intro m; induction m with
      | zero => rw [hd_succ 0]; exact hd₀_ne
      | succ m ih =>
        intro h0
        have hpos : 0 < g (d (m + 1)) (d (m + 1)) := hp _ ih
        have h1 : g (d (m + 2)) (d m) = -g (d (m + 1)) (d (m + 1)) := by
          rw [hd_succ (m + 1), hs_skew (d (m + 1)) (d m), ← hd_succ m]
        rw [h0, map_zero, LinearMap.zero_apply] at h1
        linarith
    have hd_I : ∀ m : ℕ, d (m + 1) ∈ I := by
      intro m
      change ⁅s + z + c, d m⁆ ∈ I
      rw [← lie_skew (s + z + c) (d m)]
      exact I.toSubmodule.neg_mem (I.lie_mem hx)
    let dI : ℕ → I := fun m ↦ ⟨d (m + 1), hd_I m⟩
    have had_pow : ∀ m : ℕ, ((LieAlgebra.ad ℝ I ⟨s + z + c, hx⟩) ^ m) (dI 0) = dI m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ']
        exact congrArg (LieAlgebra.ad ℝ I ⟨s + z + c, hx⟩) ih
    have hzero : d (k + 1) = 0 := by
      have h1 := congrArg (fun f : I →ₗ[ℝ] I ↦ (f (dI 0)).1) (hk ⟨s + z + c, hx⟩)
      rw [had_pow k, LinearMap.zero_apply, ZeroMemClass.coe_zero] at h1
      exact h1
    exact hd_ne k hzero

private lemma flatLieAlgebra_sum_apply {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    {ι : Type*} (s : Finset ι) (f : ι → FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) :
    (∑ a ∈ s, f a) idx = ∑ a ∈ s, f a idx := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      FlatLieAlgebra.add_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ), ih]

/-- Normal-form characterization of the nilradical (`arXiv:2310.12966v2`, Section 2.1–2.2,
`thm:milnor`): for any characteristic matrix `Λ` (`IsCharacteristicMatrix Λ`), an element `x` of
`FlatLieAlgebra k₀ l₀ m Λ` belongs to the nilradical `\mathfrak{z} \sqcup [L, L]` if and only if
its `\mathfrak{s}`-components `x (Sum.inl i)` vanish for all `i : Fin k₀`. -/
theorem mem_nilradical_flatLieAlgebra_iff {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (hΛ : IsCharacteristicMatrix Λ) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    x ∈ (LieAlgebra.center ℝ (FlatLieAlgebra k₀ l₀ m Λ) ⊔
      ⁅(⊤ : LieIdeal ℝ (FlatLieAlgebra k₀ l₀ m Λ)),
        (⊤ : LieIdeal ℝ (FlatLieAlgebra k₀ l₀ m Λ))⁆ :
      LieIdeal ℝ (FlatLieAlgebra k₀ l₀ m Λ)) ↔
      ∀ i : Fin k₀, x (Sum.inl i) = 0 := by
  let L := FlatLieAlgebra k₀ l₀ m Λ
  let zIdeal : LieIdeal ℝ L := LieAlgebra.center ℝ L
  let commIdeal : LieIdeal ℝ L := ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆
  constructor
  · intro hx
    have hx' : x ∈ zIdeal.toSubmodule ⊔ commIdeal.toSubmodule := hx
    rw [Submodule.mem_sup] at hx'
    rcases hx' with ⟨z, hz, c, hc, rfl⟩
    have hz_s : ∀ i : Fin k₀, z (Sum.inl i) = 0 := by
      have hdot : ∀ j : Fin m, ∑ p : Fin k₀, z (Sum.inl p) • Λ j p = 0 := by
        intro j
        have h0 : ⁅dOdd k₀ l₀ m Λ j, z⁆ = 0 := hz (dOdd k₀ l₀ m Λ j)
        have h1 := congrArg (fun v : L ↦ v (Sum.inr (Sum.inr (j, 1)))) h0
        simp only [FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
          flatLieBracket_dEven, dOdd_apply, ↓reduceIte, mul_one,
          FlatLieAlgebra.zero_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ), smul_eq_mul]
          at h1 ⊢
        simpa [mul_comm] using h1
      have hfun : ∑ p : Fin k₀, z (Sum.inl p) • (fun j : Fin m ↦ Λ j p) = 0 := by
        ext j
        simpa using hdot j
      exact Fintype.linearIndependent_iff.mp hΛ.2.2.1 (fun p ↦ z (Sum.inl p)) hfun
    have hc_s : ∀ y ∈ commIdeal.toSubmodule, ∀ i : Fin k₀, y (Sum.inl i) = 0 := by
      intro y hy
      have hy' : y ∈ commIdeal := hy
      refine LieSubmodule.lieSpan_induction ℝ L
        (p := fun w _ ↦ ∀ i : Fin k₀, w (Sum.inl i) = 0) ?_
        (fun i ↦ rfl)
        (fun a b _ _ ha hb i ↦ by
          simp [FlatLieAlgebra.add_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ), ha i, hb i])
        (fun r a _ ha i ↦ by
          simp [FlatLieAlgebra.smul_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ), ha i])
        (fun a b _ _ i ↦ by
          simp [FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]) hy'
      rintro w ⟨a, b, rfl⟩ i
      simp [FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
    intro i
    simp [FlatLieAlgebra.add_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
      hz_s i, hc_s c hc i]
  · intro hx_s
    let zPart : L := ∑ q : Fin l₀, x (Sum.inr (Sum.inl q)) • zVec k₀ l₀ m Λ q
    let dPart : L := ∑ j : Fin m,
      (x (Sum.inr (Sum.inr (j, 0))) • dOdd k₀ l₀ m Λ j +
        x (Sum.inr (Sum.inr (j, 1))) • dEven k₀ l₀ m Λ j)
    have hx_eq : x = zPart + dPart := by
      refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
      dsimp only [zPart, dPart]
      rw [FlatLieAlgebra.add_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
        flatLieAlgebra_sum_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
        flatLieAlgebra_sum_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
      simp only [FlatLieAlgebra.add_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
        FlatLieAlgebra.smul_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
      rcases idx with i | q | ⟨j, p⟩
      · simp [hx_s i]
      · simp
      · fin_cases p <;> simp
    have hz_mem : zPart ∈ zIdeal.toSubmodule := by
      refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
      intro y
      exact bracket_zVec_right k₀ l₀ m Λ y q
    have hd_mem : dPart ∈ commIdeal.toSubmodule := by
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.add_mem _ ?_ ?_
      · refine Submodule.smul_mem _ _ ?_
        have hrow : ∃ i₀ : Fin k₀, Λ j i₀ ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hΛ.2.1 j (funext h0)
        obtain ⟨i₀, hi₀⟩ := hrow
        have hbr : dOdd k₀ l₀ m Λ j =
            (-(Λ j i₀)⁻¹) • ⁅sVec k₀ l₀ m Λ i₀, dEven k₀ l₀ m Λ j⁆ := by
          rw [bracket_sVec_dEven, smul_smul, neg_mul_neg, inv_mul_cancel₀ hi₀, one_smul]
        rw [hbr]
        exact commIdeal.toSubmodule.smul_mem _
          (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
      · refine Submodule.smul_mem _ _ ?_
        have hrow : ∃ i₀ : Fin k₀, Λ j i₀ ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hΛ.2.1 j (funext h0)
        obtain ⟨i₀, hi₀⟩ := hrow
        have hbr : dEven k₀ l₀ m Λ j =
            (Λ j i₀)⁻¹ • ⁅sVec k₀ l₀ m Λ i₀, dOdd k₀ l₀ m Λ j⁆ := by
          rw [bracket_sVec_dOdd, smul_smul, inv_mul_cancel₀ hi₀, one_smul]
        rw [hbr]
        exact commIdeal.toSubmodule.smul_mem _
          (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
    rw [hx_eq]
    exact Submodule.add_mem_sup hz_mem hd_mem

end FlatDecomposition

end Papers.arxiv_2310_12966
