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
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Levi-Civita Connection Identities and Milnor's Orthogonal Lemma

This module proves the basic identities for the Levi-Civita connection `leviCivitaConn g hg` of a
flat Lie algebra `(L, g)` from Section 2.1 of Amine Bahayou, *Bialgebra Structures on Flat Lie
Algebras and Their Poisson-Lie Groups* (`arXiv:2310.12966v2`, Equation (`eq:koszul`) and
Theorem 2.1 `thm:milnor`):

* Koszul's identity (`leviCivitaConn_apply_inner`), skew-adjointness (`leviCivitaConn_skew`),
  torsion-freeness (`leviCivitaConn_torsionFree`), and vanishing curvature characterization
  (`isFlatLieAlgebra_iff_curvature_zero`).
* Existence of `g`-orthonormal bases on submodules and orthogonal decompositions.
* Milnor's lemma (`leviCivitaConn_apply_of_mem_orth`, `leviCivitaConn_of_mem_orth_left`): for every
  `u ∈ [L, L]^\perp`, `∇_x u = 0` and `ad_u = ∇_u`.
* Unimodularity / zero mean curvature (`mean_curvature_sum_eq_zero`): `∑_i ∇_{e_i} e_i = 0`.

## Main declarations

* `Papers.arxiv_2310_12966.leviCivitaConn_apply_inner`,
  `Papers.arxiv_2310_12966.leviCivitaConn_skew`,
  `Papers.arxiv_2310_12966.leviCivitaConn_torsionFree`,
  `Papers.arxiv_2310_12966.isFlatLieAlgebra_iff_curvature_zero`.
* `Papers.arxiv_2310_12966.leviCivitaConn_apply_of_mem_orth`,
  `Papers.arxiv_2310_12966.leviCivitaConn_of_mem_orth_left`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.1 (`eq:koszul`, `thm:milnor`).
-/

public section

namespace Papers.arxiv_2310_12966

section LeviCivitaIdentities

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Koszul's defining identity (`arXiv:2310.12966v2`, Section 2.1, `eq:koszul`):
`2 g(∇_x y, z) = g([x, y], z) + g([z, x], y) + g([z, y], x)`. -/
theorem leviCivitaConn_apply_inner {g : LinearMap.BilinForm ℝ L} (hg : g.Nondegenerate)
    (x y z : L) :
    2 * g (leviCivitaConn g hg x y) z =
      g ⁅x, y⁆ z + g ⁅z, x⁆ y + g ⁅z, y⁆ x := by
  have his := LinearMap.isLeviCivitaProduct_leviCivitaProduct (lieBracketBilin L)
    g (g.toDual hg) (fun _ _ ↦ rfl)
  rw [LinearMap.isLeviCivitaProduct_def] at his
  rw [leviCivitaConn_def]
  have hxyz := his x y z
  simp only [nsmul_eq_mul, LinearMap.koszulForm_apply] at hxyz
  exact hxyz

/-- Skew-adjointness of the Levi-Civita connection: `g(∇_x y, z) = -g(∇_x z, y)`. -/
theorem leviCivitaConn_skew {g : LinearMap.BilinForm ℝ L} (hg : g.Nondegenerate)
    (x y z : L) :
    g (leviCivitaConn g hg x y) z = -g (leviCivitaConn g hg x z) y := by
  have h1 := leviCivitaConn_apply_inner hg x y z
  have h2 := leviCivitaConn_apply_inner hg x z y
  have hxy : g ⁅y, x⁆ z = -g ⁅x, y⁆ z := by rw [← lie_skew y x, map_neg, LinearMap.neg_apply]
  have hxz : g ⁅x, z⁆ y = -g ⁅z, x⁆ y := by rw [← lie_skew x z, map_neg, LinearMap.neg_apply]
  have hyz : g ⁅y, z⁆ x = -g ⁅z, y⁆ x := by rw [← lie_skew y z, map_neg, LinearMap.neg_apply]
  linarith

/-- Torsion-freeness of the Levi-Civita connection: `∇_x y - ∇_y x = [x, y]`. -/
theorem leviCivitaConn_torsionFree {g : LinearMap.BilinForm ℝ L} (hg : g.Nondegenerate)
    (x y : L) :
    leviCivitaConn g hg x y - leviCivitaConn g hg y x = ⁅x, y⁆ := by
  rw [← sub_eq_zero]
  apply hg.1; intro z
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero]
  have h1 := leviCivitaConn_apply_inner hg x y z
  have h2 := leviCivitaConn_apply_inner hg y x z
  have hyx : g ⁅y, x⁆ z = -g ⁅x, y⁆ z := by rw [← lie_skew y x, map_neg, LinearMap.neg_apply]
  linarith

/-- Equivalence between `IsFlatLieAlgebra g` and vanishing of the Riemannian curvature tensor
(`arXiv:2310.12966v2`, Section 2.1, `eq:koszul`). -/
theorem isFlatLieAlgebra_iff_curvature_zero (g : LinearMap.BilinForm ℝ L) :
    IsFlatLieAlgebra g ↔
      g.IsSymm ∧ (∀ x : L, x ≠ 0 → 0 < g x x) ∧
        ∃ hg : g.Nondegenerate,
          ∀ x y z : L,
            leviCivitaConn g hg ⁅x, y⁆ z -
              (leviCivitaConn g hg x (leviCivitaConn g hg y z) -
                leviCivitaConn g hg y (leviCivitaConn g hg x z)) = 0 := by
  rw [isFlatLieAlgebra_def]
  refine ⟨fun ⟨hs, hp, hg, hflat⟩ ↦ ⟨hs, hp, hg, fun x y z ↦ ?_⟩,
    fun ⟨hs, hp, hg, hcurv⟩ ↦ ⟨hs, hp, hg, ?_⟩⟩
  · rw [LinearMap.isFlatPseudoRiemannianLieAlgebra_iff_algCurvature_eq_zero] at hflat
    have h := congrArg (fun f : L →ₗ[ℝ] L ↦ f z) (hflat.2.2 x y)
    simp only [LinearMap.algCurvature_apply, LinearMap.zero_apply, leviCivitaConn_torsionFree hg]
      at h
    rw [← neg_eq_zero]
    convert h using 1
    abel
  · rw [LinearMap.isFlatPseudoRiemannianLieAlgebra_iff_algCurvature_eq_zero]
    refine ⟨⟨⟨fun u ↦ lie_self u, fun x y z ↦ by
        simp [LinearMap.cyclicSum_apply, lie_jacobi]⟩, hs, hg⟩, ?_, fun x y ↦ ?_⟩
    · rw [leviCivitaConn_def]
      exact LinearMap.isLeviCivitaProduct_leviCivitaProduct
        (lieBracketBilin L) g (g.toDual hg) (fun _ _ ↦ rfl)
    ext z
    have hc := hcurv x y z
    simp only [LinearMap.algCurvature_apply, LinearMap.zero_apply, leviCivitaConn_torsionFree hg]
    rw [← neg_eq_zero]
    convert hc using 1
    abel

private noncomputable def submoduleOrthonormalBasis
    {g : LinearMap.BilinForm ℝ L} (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x)
    (K : Submodule ℝ L) :
    Σ r : ℕ, { b : Module.Basis (Fin r) ℝ K //
      ∀ i j : Fin r, g (b i) (b j) = if i = j then 1 else 0 } :=
  let gK : LinearMap.BilinForm ℝ K := g.restrict K
  have hsK : gK.IsSymm := ⟨fun x y ↦ hs.eq x y⟩
  have hpK : ∀ x : K, x ≠ 0 → 0 < gK x x := fun x hx ↦
    hp x (fun h0 ↦ hx (Subtype.ext h0))
  let coreK : InnerProductSpace.Core ℝ K :=
    { inner := fun x y ↦ gK x y
      conj_inner_symm := fun x y ↦ by simpa using hsK.eq y x
      re_inner_nonneg := fun x ↦ by
        by_cases hx : x = 0
        · simp [hx]
        · exact le_of_lt (hpK x hx)
      definite := fun x h ↦ by
        by_contra hx
        exact (hpK x hx).ne' h
      add_left := fun x y z ↦ by simp
      smul_left := fun x y r ↦ by simp }
  let instN : NormedAddCommGroup K := coreK.toNormedAddCommGroup
  let instI : InnerProductSpace ℝ K := InnerProductSpace.ofCore coreK.toCore
  ⟨Module.finrank ℝ K,
    ⟨(stdOrthonormalBasis (𝕜 := ℝ) (E := K)).toBasis, fun i j ↦ by
      have horth := orthonormal_iff_ite.mp
        (stdOrthonormalBasis (𝕜 := ℝ) (E := K)).orthonormal i j
      exact horth⟩⟩

lemma exists_submodule_orthonormal_basis
    {g : LinearMap.BilinForm ℝ L} (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x)
    (K : Submodule ℝ L) :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) ℝ K),
      ∀ i j : Fin r, g (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨r, b, hb⟩ := submoduleOrthonormalBasis hs hp K
  exact ⟨r, b, hb⟩

lemma exists_orthonormal_basis_of_isSymm_of_posDef
    {g : LinearMap.BilinForm ℝ L} (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x) :
    ∃ (n : ℕ) (e : Module.Basis (Fin n) ℝ L),
      ∀ i j : Fin n, g (e i) (e j) = if i = j then 1 else 0 := by
  obtain ⟨n, b, hb⟩ := exists_submodule_orthonormal_basis hs hp ⊤
  let e : Module.Basis (Fin n) ℝ L := b.map (Submodule.topEquiv)
  refine ⟨n, e, fun i j ↦ ?_⟩
  simpa [e] using hb i j

lemma exists_orth_decomp_of_isSymm_of_posDef
    {g : LinearMap.BilinForm ℝ L} (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x)
    (K : Submodule ℝ L) (w : L) :
    ∃ k ∈ K, ∃ u ∈ K.orthogonalBilin g, w = k + u := by
  obtain ⟨r, b, hb⟩ := exists_submodule_orthonormal_basis hs hp K
  let k : K := ∑ i : Fin r, g w (b i) • b i
  refine ⟨(k : L), k.2, w - (k : L), fun a ha ↦ ?_, (add_sub_cancel (k : L) w).symm⟩
  have hbas : ∀ j : Fin r, g (b j) (w - (k : L)) = 0 := by
    intro j
    rw [map_sub (g (b j)) w (k : L), hs.eq (b j) w, sub_eq_zero]
    simp only [k, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, hb,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let aK : K := ⟨a, ha⟩
  have ha_eq : a = ∑ j : Fin r, b.repr aK j • (b j : L) := by
    have h0 := congrArg Subtype.val (b.sum_repr aK)
    rw [Submodule.coe_sum] at h0
    simp only [Submodule.coe_smul] at h0
    exact h0.symm
  rw [ha_eq]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbas,
    mul_zero, Finset.sum_const_zero]

omit [FiniteDimensional ℝ L] in
private lemma selfAdjoint_skewAdjoint_bilin_sum_eq_zero
    {g : LinearMap.BilinForm ℝ L} (hs : g.IsSymm)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ L) (he : ∀ i j : ι, g (e i) (e j) = if i = j then 1 else 0)
    (S A : L →ₗ[ℝ] L)
    (hS : ∀ x y : L, g (S x) y = g x (S y))
    (hA : ∀ x y : L, g (A x) y = -g x (A y)) :
    ∑ i : ι, g (A (e i)) (S (e i)) = 0 := by
  have hrepr : ∀ (v : L) (j : ι), e.repr v j = g (e j) v := by
    intro v j
    conv_rhs => rw [← e.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, he, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : ∀ i : ι, g (A (e i)) (S (e i)) =
      ∑ j : ι, g (A (e i)) (e j) * g (e j) (S (e i)) := by
    intro i
    conv_lhs => rw [← e.sum_repr (S (e i))]
    simp only [map_sum, map_smul, smul_eq_mul, hrepr]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∑ j : ι, ∑ i : ι, g (A (e i)) (e j) * g (e j) (S (e i)) =
      -∑ j : ι, ∑ i : ι, g (A (e j)) (e i) * g (e i) (S (e j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA (e i) (e j), hs.eq (e i) (A (e j)), hs.eq (e j) (S (e i)), hS (e i) (e j)]
    ring
  have hswap : (∑ j : ι, ∑ i : ι, g (A (e i)) (e j) * g (e j) (S (e i))) =
      ∑ j : ι, ∑ i : ι, g (A (e j)) (e i) * g (e i) (S (e j)) := Finset.sum_comm
  linarith

/-- Milnor's lemma for elements orthogonal to the commutator ideal `[L, L]`:
if `u ∈ [L, L]^\perp` in a flat Lie algebra `(L, g)`, then `∇_x u = 0` for all `x ∈ L`. -/
theorem leviCivitaConn_apply_of_mem_orth {g : LinearMap.BilinForm ℝ L}
    (hflat : IsFlatLieAlgebra g) (hg : g.Nondegenerate)
    (u : L) (hu : ∀ x y : L, g ⁅x, y⁆ u = 0) (x : L) :
    leviCivitaConn g hg x u = 0 := by
  obtain ⟨hs, hp, _, hcurv⟩ := (isFlatLieAlgebra_iff_curvature_zero g).mp hflat
  obtain ⟨n, e, he⟩ := exists_orthonormal_basis_of_isSymm_of_posDef hs hp
  let S : L →ₗ[ℝ] L := LinearMap.flip (leviCivitaConn g hg) u
  let A : L →ₗ[ℝ] L := leviCivitaConn g hg u
  have hS : ∀ a b : L, g (S a) b = g a (S b) := by
    intro a b
    have h1 := leviCivitaConn_apply_inner hg a u b
    have h2 := leviCivitaConn_apply_inner hg b u a
    have h1' : 2 * g (S a) b = g ⁅a, u⁆ b + g ⁅b, u⁆ a := by
      change 2 * g (leviCivitaConn g hg a u) b = _
      rw [hu b a, add_zero] at h1
      exact h1
    have h2' : 2 * g (S b) a = g ⁅b, u⁆ a + g ⁅a, u⁆ b := by
      change 2 * g (leviCivitaConn g hg b u) a = _
      rw [hu a b, add_zero] at h2
      exact h2
    have hsym := hs.eq (S b) a
    linarith
  have hA : ∀ a b : L, g (A a) b = -g a (A b) := fun a b ↦ by
    rw [leviCivitaConn_skew hg u a b, hs.eq]
  have huu : A u = 0 := by
    apply hg.1; intro z
    have h1 := leviCivitaConn_apply_inner hg u u z
    have hzu : g ⁅z, u⁆ u = 0 := hu z u
    change 2 * g (A u) z = _ at h1
    simp only [lie_self, map_zero, LinearMap.zero_apply, hzu, add_zero] at h1
    linarith
  have hSA : ∀ a : L, S (S a) = S (A a) - A (S a) := by
    intro a
    have h1 := hcurv a u u
    have h2 : ⁅a, u⁆ = S a - A a := by
      rw [← leviCivitaConn_torsionFree hg a u]; rfl
    change S ⁅a, u⁆ - (leviCivitaConn g hg a (A u) - A (S a)) = 0 at h1
    rw [huu, map_zero, zero_sub, sub_neg_eq_add, h2, map_sub] at h1
    rw [← sub_eq_zero]
    convert h1 using 1
    abel
  have htr := selfAdjoint_skewAdjoint_bilin_sum_eq_zero hs e he S A hS hA
  have hnorm_sum : ∑ i : Fin n, g (S (e i)) (S (e i)) = 0 := by
    have hterm : ∀ i : Fin n, g (S (e i)) (S (e i)) = 2 * g (A (e i)) (S (e i)) := by
      intro i
      rw [hS (e i) (S (e i)), hSA, map_sub (g (e i)),
        ← hS (e i) (A (e i)), hs.eq (S (e i)) (A (e i)),
        sub_eq_add_neg, ← hA (e i) (S (e i)), two_mul]
    simp_rw [hterm, ← Finset.mul_sum, htr, mul_zero]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ g (S (e i)) (S (e i)) := by
    intro i _
    by_cases h0 : S (e i) = 0
    · simp [h0]
    · exact le_of_lt (hp (S (e i)) h0)
  have hzero_basis : ∀ i : Fin n, S (e i) = 0 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hnorm_sum i (Finset.mem_univ i)
    by_contra hne
    exact (hp (S (e i)) hne).ne' hi
  have hS_zero : S = 0 := e.ext hzero_basis
  exact congrArg (fun f : L →ₗ[ℝ] L ↦ f x) hS_zero

/-- Consequently, `ad_u = ∇_u` for every `u ∈ [L, L]^\perp`. -/
theorem leviCivitaConn_of_mem_orth_left {g : LinearMap.BilinForm ℝ L}
    (hflat : IsFlatLieAlgebra g) (hg : g.Nondegenerate)
    (u : L) (hu : ∀ x y : L, g ⁅x, y⁆ u = 0) (x : L) :
    ⁅u, x⁆ = leviCivitaConn g hg u x := by
  rw [← leviCivitaConn_torsionFree hg u x, leviCivitaConn_apply_of_mem_orth hflat hg u hu x,
    sub_zero]

lemma mean_curvature_sum_eq_zero {g : LinearMap.BilinForm ℝ L}
    (hflat : IsFlatLieAlgebra g) (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x)
    (hg : g.Nondegenerate) {n : ℕ} (e : Module.Basis (Fin n) ℝ L)
    (he : ∀ i j : Fin n, g (e i) (e j) = if i = j then 1 else 0) :
    ∑ i : Fin n, leviCivitaConn g hg (e i) (e i) = 0 := by
  let comm : Submodule ℝ L :=
    (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L).toSubmodule
  let U : Submodule ℝ L := comm.orthogonalBilin g
  have horth_comm : ∀ u ∈ U, ∀ x y : L, g ⁅x, y⁆ u = 0 := fun u hu x y ↦
    hu ⁅x, y⁆ (LieSubmodule.lie_mem_lie trivial trivial)
  have hrepr : ∀ (v : L) (j : Fin n), e.repr v j = g v (e j) := by
    intro v j
    conv_rhs => rw [← e.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  apply hg.1; intro w
  rw [map_sum, LinearMap.sum_apply]
  have hterm : ∀ i : Fin n, g (leviCivitaConn g hg (e i) (e i)) w = g ⁅w, e i⁆ (e i) := by
    intro i
    rw [leviCivitaConn_skew hg (e i) (e i) w, ← leviCivitaConn_torsionFree hg w (e i),
      map_sub, LinearMap.sub_apply]
    have hself : g (leviCivitaConn g hg w (e i)) (e i) = 0 := by
      have hsk := leviCivitaConn_skew hg w (e i) (e i)
      linarith
    rw [hself]
    ring
  simp_rw [hterm]
  obtain ⟨c, hc, u, huU, hcu⟩ := exists_orth_decomp_of_isSymm_of_posDef hs hp comm w
  rw [hcu]
  simp only [add_lie, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  have hu_tr : ∑ i : Fin n, g ⁅u, e i⁆ (e i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [leviCivitaConn_of_mem_orth_left hflat hg u (horth_comm u huU) (e i)]
    have hsk := leviCivitaConn_skew hg u (e i) (e i)
    have hsym := hs.eq (leviCivitaConn g hg u (e i)) (e i)
    linarith
  have hc_tr : ∑ i : Fin n, g ⁅c, e i⁆ (e i) = 0 := by
    have hbr : ∀ a b : L, ∑ i : Fin n, g ⁅⁅a, b⁆, e i⁆ (e i) = 0 := by
      intro a b
      have hjac : ∀ i : Fin n, ⁅⁅a, b⁆, e i⁆ = ⁅a, ⁅b, e i⁆⁆ - ⁅b, ⁅a, e i⁆⁆ := fun i ↦ by
        rw [leibniz_lie a b (e i), add_sub_cancel_right]
      simp_rw [hjac, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
      have hexpand : ∀ p q : L, ∑ i : Fin n, g ⁅p, ⁅q, e i⁆⁆ (e i) =
          ∑ i : Fin n, ∑ j : Fin n, g ⁅q, e i⁆ (e j) * g ⁅p, e j⁆ (e i) := by
        intro p q
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [← e.sum_repr ⁅q, e i⁆]
        simp only [lie_sum, lie_smul, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul, hrepr]
      rw [hexpand a b, hexpand b a, Finset.sum_comm]
      simp_rw [mul_comm (g ⁅a, _⁆ _)]
      exact sub_self _
    have hc' : c ∈ (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L) := hc
    refine LieSubmodule.lieSpan_induction ℝ L
      (p := fun y _ ↦ ∑ i : Fin n, g ⁅y, e i⁆ (e i) = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by
        simp only [add_lie, map_add, LinearMap.add_apply, Finset.sum_add_distrib, hx, hy,
          add_zero])
      (fun r x _ hx ↦ by
        simp only [smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          hx, mul_zero])
      (fun x z _ _ ↦ hbr x z) hc'
    intro z hz; obtain ⟨a, b, rfl⟩ := hz; exact hbr a b
  rw [hc_tr, hu_tr, add_zero]

/-- Orthogonal complement properties of `[M, M]` in a finite-dimensional flat Lie algebra
`(M, gM)`: `[U, U] = 0`, `∇_b u = 0` for `b ∈ [M, M]` and `u ∈ U`, and `[M, M]` is closed
under `∇`. -/
lemma flat_orth_comm_props
    {M : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    {gM : LinearMap.BilinForm ℝ M} (hflatM : IsFlatLieAlgebra gM)
    (hsM : gM.IsSymm) (hpM : ∀ x : M, x ≠ 0 → 0 < gM x x) (hgM : gM.Nondegenerate) :
    let commM : Submodule ℝ M :=
      (⁅(⊤ : LieIdeal ℝ M), (⊤ : LieIdeal ℝ M)⁆ : LieIdeal ℝ M).toSubmodule
    let U : Submodule ℝ M := commM.orthogonalBilin gM
    (∀ u ∈ U, ∀ v ∈ U, ⁅u, v⁆ = 0) ∧
    (∀ u ∈ U, ∀ b ∈ commM, leviCivitaConn gM hgM b u = 0) ∧
    (∀ x ∈ commM, ∀ y ∈ commM, leviCivitaConn gM hgM x y ∈ commM) := by
  intro commM U
  have horth_comm : ∀ u ∈ U, ∀ x y : M, gM ⁅x, y⁆ u = 0 := fun u hu x y ↦
    hu ⁅x, y⁆ (LieSubmodule.lie_mem_lie trivial trivial)
  have hSu_zero : ∀ u ∈ U, ∀ x : M, leviCivitaConn gM hgM x u = 0 := fun u hu x ↦
    leviCivitaConn_apply_of_mem_orth hflatM hgM u (horth_comm u hu) x
  have hU_abel : ∀ u ∈ U, ∀ v ∈ U, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    rw [← leviCivitaConn_torsionFree hgM u v, hSu_zero v hv u, hSu_zero u hu v, sub_self]
  have hcomm_closed : ∀ x ∈ commM, ∀ y ∈ commM, leviCivitaConn gM hgM x y ∈ commM := by
    intro x _ y _
    obtain ⟨b, hb, w, hw, hbw⟩ :=
      exists_orth_decomp_of_isSymm_of_posDef hsM hpM commM (leviCivitaConn gM hgM x y)
    have hw0 : w = 0 := by
      have h1 : gM (leviCivitaConn gM hgM x y) w = 0 := by
        rw [leviCivitaConn_skew hgM x y w, hSu_zero w hw x, map_zero, LinearMap.zero_apply,
          neg_zero]
      rw [hbw, map_add, LinearMap.add_apply, hw b hb, zero_add] at h1
      by_contra hne
      exact (hpM w hne).ne' h1
    simpa [hbw, hw0] using hb
  exact ⟨hU_abel, fun u hu b _ ↦ hSu_zero u hu b, hcomm_closed⟩

end LeviCivitaIdentities

end Papers.arxiv_2310_12966
