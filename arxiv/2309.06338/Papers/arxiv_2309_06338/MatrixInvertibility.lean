module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Arora, Rajiv Mishra, "Eccentric graph
   of trees and their Cartesian products", arXiv:2309.06338v1, https://arxiv.org/abs/2309.06338,
   DOI: https://doi.org/10.1016/j.disc.2024.114062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2309_06338.GridsAndCycles

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Kronecker Factorization and Singularity of Shifted Tree Eccentricity Matrices (Section 5A)

Formalizes Section 5A (`\label{sec:Invertibilty of EG}`, `Verson2.tex:2149-2245`) of Anita Arora
and Rajiv Mishra, *Eccentric graph of trees and their Cartesian products* (`arXiv:2309.06338v1`):
**Definition 6** (`kronecker_apply_eq`, `det_kronecker_eq`), hypercube antidiagonal Kronecker
factorization (`shiftedEccentMatrix`, `hypercubeAntidiag`,
`eccentMatrix_boxProd_boxPower_pathGraph_two_eq_kronecker`, star/`P₄` invertibility), and
**Lemma 3** (`det_eccentMatrix_boxProd_boxPower_pathGraph_two_eq_zero`,
`not_isUnit_eccentMatrix_boxProd_boxPower_pathGraph_two`). Theorem 6 and the multi-regime witness
are proved in `Papers.arxiv_2309_06338.ProductInvertibility`.

## Main declarations

- `Papers.arxiv_2309_06338.kronecker_apply_eq`, `Papers.arxiv_2309_06338.det_kronecker_eq`
- `Papers.arxiv_2309_06338.shiftedEccentMatrix`, `Papers.arxiv_2309_06338.hypercubeAntidiag`,
  `Papers.arxiv_2309_06338.eccentMatrix_boxProd_boxPower_pathGraph_two_eq_kronecker`,
  `Papers.arxiv_2309_06338.isUnit_shiftedEccentMatrix_of_isStar`,
  `Papers.arxiv_2309_06338.isUnit_shiftedEccentMatrix_pathGraph_four`
- `Papers.arxiv_2309_06338.det_eccentMatrix_boxProd_boxPower_pathGraph_two_eq_zero`,
  `Papers.arxiv_2309_06338.not_isUnit_eccentMatrix_boxProd_boxPower_pathGraph_two`

## Source correspondence & errata

Corresponds to `Verson2.tex`, Section 5 (lines 2149–2245). None of
the statements formalized here require errata.
-/

public section

namespace Papers.arxiv_2309_06338

open SimpleGraph Matrix
open scoped Kronecker

/-! ### 1. Definition 6: Kronecker Product and Determinant Identity -/

section KroneckerPrelims

/-- **Definition 6** (`\label{def:KronProdMat}`, `Verson2.tex:2153-2163`): entrywise specification
of the Kronecker product `A ⊗ₖ B` (`Matrix.kroneckerMap (· * ·)`). -/
theorem kronecker_apply_eq {m n p q α : Type*} [Mul α] (A : Matrix m n α) (B : Matrix p q α)
    (i : m) (r : p) (j : n) (s : q) :
    (A ⊗ₖ B) (i, r) (j, s) = A i j * B r s :=
  rfl

/-- Determinant of a Kronecker product of square matrices (`Verson2.tex:2164`):
`det (A ⊗ₖ B) = (det A)^|q| * (det B)^|p|`. -/
theorem det_kronecker_eq {p q R : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    [CommRing R] (A : Matrix p p R) (B : Matrix q q R) :
    (A ⊗ₖ B).det = A.det ^ Fintype.card q * B.det ^ Fintype.card p :=
  Matrix.det_kronecker A B

private def twoRowCoef {n R : Type*} [DecidableEq n] [Zero R] [Neg R]
    (a b : n) (ra rb : R) : n → R :=
  fun w ↦ if w = a then ra else if w = b then -rb else 0

private lemma vecMul_twoRowCoef_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) {a b : n} (hab : a ≠ b) (ra rb : R) (y : n) :
    M.vecMul (twoRowCoef a b ra rb) y = ra * M a y - rb * M b y := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have htail : (∑ x ∈ (Finset.univ.erase a).erase b, twoRowCoef a b ra rb x * M x y) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
      simp [twoRowCoef, hxa, hxb]
  rw [htail, add_zero]
  simp only [twoRowCoef, ↓reduceIte, hab.symm, neg_mul]
  ring

private def finsetSubCoef {n R : Type*} [DecidableEq n] [Zero R] [Neg R]
    (S : Finset n) (c : n) (ra rb : R) : n → R :=
  fun w ↦ if w = c then -rb else if w ∈ S then ra else 0

private lemma vecMul_finsetSubCoef_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) {S : Finset n} {c : n} (hc : c ∉ S) (ra rb : R) (y : n) :
    M.vecMul (finsetSubCoef S c ra rb) y = (∑ q ∈ S, ra * M q y) - rb * M c y := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hsub_S : S ⊆ Finset.univ.erase c := fun q hq ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hc (h ▸ hq), Finset.mem_univ q⟩
  have hsum_eq : (∑ w ∈ Finset.univ.erase c, finsetSubCoef S c ra rb w * M w y) =
      ∑ q ∈ S, ra * M q y := by
    rw [← Finset.sum_subset hsub_S]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqc : q ≠ c := fun h ↦ hc (h ▸ hq)
      simp [finsetSubCoef, hqc, hq]
    · intro w hw hwnS
      have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
      simp [finsetSubCoef, hwc, hwnS]
  rw [hsum_eq]
  simp only [finsetSubCoef, ↓reduceIte, neg_mul]
  ring

private lemma isUnit_of_mulVec_eq_zero_imp {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} (hker : ∀ x : n → K, A.mulVec x = 0 → x = 0) :
    IsUnit A := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ sub_eq_zero.mp (hker (x - y) ?_)
  rw [Matrix.mulVec_sub, hxy, sub_self]

end KroneckerPrelims

/-! ### 2. Star Diameter Characterization and Hypercube Antidiagonal Factorization -/

section HypercubeKronecker

/-- On any nontrivial finite tree `T`, `T.IsStar` holds if and only if `T.diam ≤ 2`. -/
theorem isStar_iff_diam_le_two_of_isTree {V : Type*} [Finite V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.IsStar ↔ T.diam ≤ 2 := by
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  constructor
  · rintro ⟨_, c, hc⟩
    obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
    rw [← huv]
    have hle : ∀ x : V, T.dist x c ≤ 1 := fun x ↦ by
      by_cases hxc : x = c
      · rw [hxc, SimpleGraph.dist_self]; omega
      · exact (dist_eq_one_iff_adj.mpr (hc x hxc).symm).le
    have huc := hle u
    have hvc := hle v
    have htri := hT.connected.dist_triangle (u := u) (v := c) (w := v)
    have hcv : T.dist c v = T.dist v c := SimpleGraph.dist_comm
    omega
  · intro hle2
    refine ⟨hT, ?_⟩
    rcases le_or_gt T.diam 1 with hle1 | hgt1
    · obtain ⟨c⟩ := ‹Nontrivial V›.to_nonempty
      refine ⟨c, fun v hvc ↦ dist_eq_one_iff_adj.mp ?_⟩
      have hpos := (hT.connected c v).pos_dist_of_ne hvc.symm
      have hd := dist_le_diam (G := T) (u := c) (v := v) hed
      omega
    · have hd2 : T.diam = 2 := by omega
      obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
      rw [hd2] at huv
      let p := hT.uniquePath u v
      have hp_len : p.length = 2 := (hT.uniquePath_length_eq_dist u v).trans huv
      let c := p.getVert 1
      have hcu : T.Adj u c := by simpa [c] using p.adj_getVert_succ (i := 0) (by omega)
      have hcv : T.Adj c v := by
        have h := p.adj_getVert_succ (i := 1) (by omega)
        have h2 : p.getVert 2 = v := by rw [← hp_len, Walk.getVert_length]
        rwa [h2] at h
      refine ⟨c, fun w hwc ↦ ?_⟩
      let H := hT.pathSubgraph u v
      have hH : H.IsSubtree := hT.isSubtree_pathSubgraph u v
      set z := hT.nearestSubtreeVertex hH w
      have hz_supp : z.1 ∈ p.support := hT.mem_verts_pathSubgraph_iff.mp z.2
      obtain ⟨idx, hidx_eq, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
      have hsu : T.dist w u = T.dist w z.1 + T.dist z.1 u :=
        hT.nearestSubtreeVertex_spec hH w ⟨u, hT.left_mem_verts_pathSubgraph u v⟩
      have hsv : T.dist w v = T.dist w z.1 + T.dist z.1 v :=
        hT.nearestSubtreeVertex_spec hH w ⟨v, hT.right_mem_verts_pathSubgraph u v⟩
      have hwu_le : T.dist w u ≤ 2 := hd2 ▸ dist_le_diam hed
      have hwv_le : T.dist w v ≤ 2 := hd2 ▸ dist_le_diam hed
      have hidx_cases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
      rcases hidx_cases with rfl | rfl | rfl
      · simp only [Walk.getVert_zero] at hidx_eq
        have hzu0 : T.dist z.1 u = 0 := by rw [← hidx_eq, SimpleGraph.dist_self]
        have hzv2 : T.dist z.1 v = 2 := by rw [← hidx_eq]; exact huv
        have hwu0 : T.dist w u = 0 := by omega
        rw [hT.connected.dist_eq_zero_iff.mp hwu0]
        exact hcu.symm
      · have hzc : z.1 = c := hidx_eq.symm
        have hcu_d : T.dist c u = 1 := dist_eq_one_iff_adj.mpr hcu.symm
        rw [hzc, hcu_d] at hsu
        have hpos := (hT.connected w c).pos_dist_of_ne hwc
        have hd1 : T.dist c w = 1 := by rw [SimpleGraph.dist_comm]; omega
        exact dist_eq_one_iff_adj.mp hd1
      · have hzv : z.1 = v := by
          have hl : p.getVert 2 = p.getVert p.length := by rw [hp_len]
          rw [← hidx_eq, hl, Walk.getVert_length]
        have hvu : T.dist v u = 2 := SimpleGraph.dist_comm.trans huv
        rw [hzv, hvu] at hsu
        have hwv0 : T.dist w v = 0 := by omega
        rw [hT.connected.dist_eq_zero_iff.mp hwv0]
        exact hcv

/-- Shifted eccentricity matrix of `G` with shift `m : ℕ`: `(u, v)`-entry
`((G.dist u v + m : ℕ) : R)` when `G.eccentricGraph.Adj u v`, and `0` otherwise
(`Verson2.tex:2203-2209, 2224-2229`). -/
noncomputable def shiftedEccentMatrix {V : Type*} (G : SimpleGraph V) (m : ℕ) (R : Type*)
    [Zero R] [NatCast R] : Matrix V V R := by
  classical
  exact Matrix.of fun u v ↦ if G.eccentricGraph.Adj u v then ((G.dist u v + m : ℕ) : R) else 0

/-- Entry of `shiftedEccentMatrix G m R` on an eccentric-graph edge. -/
theorem shiftedEccentMatrix_apply_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.eccentricGraph.Adj u v) (m : ℕ) (R : Type*) [Zero R] [NatCast R] :
    shiftedEccentMatrix G m R u v = ((G.dist u v + m : ℕ) : R) := by
  classical
  simp only [shiftedEccentMatrix, Matrix.of_apply, h, ↓reduceIte]

/-- Entry of `shiftedEccentMatrix G m R` off the eccentric-graph edges. -/
theorem shiftedEccentMatrix_apply_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : ¬ G.eccentricGraph.Adj u v) (m : ℕ) (R : Type*) [Zero R] [NatCast R] :
    shiftedEccentMatrix G m R u v = 0 := by
  classical
  simp only [shiftedEccentMatrix, Matrix.of_apply, h, ↓reduceIte]

private lemma det_shiftedEccentMatrix_eq_zero_of_rat_vecMul {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (m : ℕ)
    (hdep : ∃ c : V → ℚ, (∃ i, c i ≠ 0) ∧ (shiftedEccentMatrix G m ℚ).vecMul c = 0)
    (R : Type*) [CommRing R] :
    (shiftedEccentMatrix G m R).det = 0 := by
  obtain ⟨c, ⟨i₀, hi₀⟩, hvec⟩ := hdep
  have hne : c ≠ 0 := fun h0 ↦ hi₀ (by simp [h0])
  have hnot_inj : ¬ Function.Injective (shiftedEccentMatrix G m ℚ).vecMul := fun hinj ↦
    hne (hinj (hvec.trans (Matrix.zero_vecMul _).symm))
  have hnot_unit : ¬ IsUnit (shiftedEccentMatrix G m ℚ) :=
    mt Matrix.vecMul_injective_iff_isUnit.mpr hnot_inj
  have hdet_q : (shiftedEccentMatrix G m ℚ).det = 0 := by
    rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot_unit
  have hmap_q : (Int.castRingHom ℚ).mapMatrix (shiftedEccentMatrix G m ℤ) =
      shiftedEccentMatrix G m ℚ := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases h : G.eccentricGraph.Adj i j
    · simp [shiftedEccentMatrix_apply_of_adj h]
    · simp [shiftedEccentMatrix_apply_of_not_adj h]
  have hdet_z : (shiftedEccentMatrix G m ℤ).det = 0 := by
    have hm := RingHom.map_det (Int.castRingHom ℚ) (shiftedEccentMatrix G m ℤ)
    rw [hmap_q, hdet_q] at hm
    simpa using hm
  have hmap_r : (Int.castRingHom R).mapMatrix (shiftedEccentMatrix G m ℤ) =
      shiftedEccentMatrix G m R := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases h : G.eccentricGraph.Adj i j
    · simp [shiftedEccentMatrix_apply_of_adj h]
    · simp [shiftedEccentMatrix_apply_of_not_adj h]
  have hm := RingHom.map_det (Int.castRingHom R) (shiftedEccentMatrix G m ℤ)
  rw [hmap_r, hdet_z, map_zero] at hm
  exact hm.symm

/-- Antidiagonal `2^m × 2^m` matrix `J_{2^m}` on `Fin m → Fin 2` (`Verson2.tex:2210-2211`), with
entry `1` on antipodal pairs (`∀ j, h j ≠ g j`) and `0` otherwise. -/
def hypercubeAntidiag (m : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) R :=
  Matrix.of fun h g ↦ if ∀ j : Fin m, h j ≠ g j then 1 else 0

private lemma fin2_ne_iff_sub (a b : Fin 2) : a ≠ b ↔ b = 1 - a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_sub_sub (a : Fin 2) : 1 - (1 - a) = a := by
  fin_cases a <;> rfl

private lemma isEccentricTo_pathGraph_two_iff (a b : Fin 2) :
    (pathGraph 2).IsEccentricTo a b ↔ b ≠ a := by
  rw [isEccentricTo_pathGraph_iff (by decide)]
  fin_cases a <;> fin_cases b <;> decide

private lemma dist_pathGraph_two_of_ne {a b : Fin 2} (h : a ≠ b) :
    (pathGraph 2).dist a b = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [dist_pathGraph]

private lemma hypercubeAntidiag_iff_flip {m : ℕ} (h g : Fin m → Fin 2) :
    (∀ j : Fin m, h j ≠ g j) ↔ g = fun j ↦ 1 - h j := by
  rw [funext_iff]
  exact forall_congr' fun j ↦ fin2_ne_iff_sub (h j) (g j)

/-- `hypercubeAntidiag m R` is an involution (`J_{2^m}^2 = I`), hence invertible over any
commutative ring (`Verson2.tex:2219`). -/
theorem hypercubeAntidiag_mul_self (m : ℕ) (R : Type*) [Semiring R] :
    hypercubeAntidiag m R * hypercubeAntidiag m R = 1 := by
  ext h l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hypercubeAntidiag, Matrix.of_apply, hypercubeAntidiag_iff_flip]
  let f : Fin m → Fin 2 := fun j ↦ 1 - h j
  rw [Finset.sum_eq_single f]
  · have hff : (fun j ↦ 1 - (1 - h j)) = h := funext fun j ↦ fin2_sub_sub (h j)
    dsimp only [f]
    rw [hff]
    by_cases hhl : h = l
    · simp [hhl]
    · simp [hhl, Ne.symm hhl]
  · intro g _ hgf
    have hgf' : ¬ (g = fun j ↦ 1 - h j) := hgf
    simp only [hgf', ↓reduceIte, zero_mul]
  · intro hf; exact (hf (Finset.mem_univ f)).elim

/-- `det (hypercubeAntidiag m R)` is a unit in every commutative ring `R`. -/
theorem isUnit_det_hypercubeAntidiag (m : ℕ) (R : Type*) [CommRing R] :
    IsUnit (hypercubeAntidiag m R).det :=
  Matrix.isUnit_det_of_right_inverse (hypercubeAntidiag_mul_self m R)

/-- Kronecker product factorization (`Verson2.tex:2203-2211, 2224-2230`): for every nontrivial
finite connected graph `G`, `(G □ boxPower m (pathGraph 2)).eccentMatrix R` equals
`shiftedEccentMatrix G m R ⊗ₖ hypercubeAntidiag m R`. -/
theorem eccentMatrix_boxProd_boxPower_pathGraph_two_eq_kronecker {V : Type*}
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (m : ℕ) (R : Type*)
    [CommSemiring R] :
    (G □ boxPower m (pathGraph 2)).eccentMatrix R =
      shiftedEccentMatrix G m R ⊗ₖ hypercubeAntidiag m R := by
  classical
  ext ⟨u, h⟩ ⟨v, g⟩
  rw [kronecker_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsub : Subsingleton (Fin 0 → Fin 2) := inferInstance
    let e0 : G □ boxPower 0 (pathGraph 2) ≃g G :=
      { toFun := Prod.fst
        invFun := fun x ↦ (x, Fin.elim0)
        left_inv := fun (x, f) ↦ Prod.ext rfl (Subsingleton.elim _ f)
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {p q} ↦ by
          rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
          dsimp
          rw [boxProd_adj]
          refine ⟨fun h1 ↦ Or.inl ⟨h1, Subsingleton.elim _ _⟩, ?_⟩
          rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact h1
          · obtain ⟨j, _, _⟩ := boxPower_adj.mp h2; exact j.elim0 }
    have hadj_eq : (G □ boxPower 0 (pathGraph 2)).eccentricGraph.Adj (u, h) (v, g) ↔
        G.eccentricGraph.Adj u v := e0.eccentricGraphIso.map_rel_iff.symm
    have hdist_eq : (G □ boxPower 0 (pathGraph 2)).dist (u, h) (v, g) = G.dist u v :=
      (e0.dist_eq (u, h) (v, g)).symm
    have hJ : hypercubeAntidiag 0 R h g = 1 := by simp [hypercubeAntidiag]
    rw [hJ, mul_one]
    by_cases hadj : G.eccentricGraph.Adj u v
    · rw [(G □ boxPower 0 (pathGraph 2)).eccentMatrix_apply_of_adj R (hadj_eq.mpr hadj), hdist_eq]
      simp only [shiftedEccentMatrix, Matrix.of_apply, hadj, ↓reduceIte, add_zero]
    · rw [(G □ boxPower 0 (pathGraph 2)).eccentMatrix_apply_of_not_adj R (mt hadj_eq.mp hadj)]
      simp only [shiftedEccentMatrix, Matrix.of_apply, hadj, ↓reduceIte]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have : Nontrivial (Fin m → Fin 2) :=
      ⟨fun _ ↦ 0, fun _ ↦ 1, fun heq ↦ by simpa using congrFun heq ⟨0, hm⟩⟩
    have hbox_conn : (boxPower m (pathGraph 2)).Connected :=
      boxPower_connected (connected_pathGraph_add_one 1)
    have hbox_ecc : ∀ x y : Fin m → Fin 2,
        (boxPower m (pathGraph 2)).IsEccentricTo x y ↔ ∀ j : Fin m, y j ≠ x j := by
      intro x y
      rw [boxPower_def, isEccentricTo_piBoxProd_iff]
      exact forall_congr' fun j ↦ isEccentricTo_pathGraph_two_iff (x j) (y j)
    have hadj_iff : (G □ boxPower m (pathGraph 2)).eccentricGraph.Adj (u, h) (v, g) ↔
        G.eccentricGraph.Adj u v ∧ ∀ j : Fin m, h j ≠ g j := by
      rw [eccentricGraph_adj, isEccentricTo_boxProd_iff, isEccentricTo_boxProd_iff,
        hbox_ecc, hbox_ecc, eccentricGraph_adj]
      refine ⟨?_, ?_⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, fun j ↦ (h2 j).symm⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, fun j ↦ (h2 j).symm⟩
        · exact Or.inr ⟨h1, h2⟩
    by_cases hanti : ∀ j : Fin m, h j ≠ g j
    · have hdist_box : (boxPower m (pathGraph 2)).dist h g = m := by
        rw [boxPower_def, dist_piBoxProd_eq_sum (fun _ ↦ connected_pathGraph_add_one 1)]
        have hterm : ∀ j : Fin m, (pathGraph 2).dist (h j) (g j) = 1 :=
          fun j ↦ dist_pathGraph_two_of_ne (hanti j)
        simp [hterm]
      have hJ : hypercubeAntidiag m R h g = 1 := by simp [hypercubeAntidiag, hanti]
      rw [hJ, mul_one]
      by_cases hadj : G.eccentricGraph.Adj u v
      · rw [(G □ boxPower m (pathGraph 2)).eccentMatrix_apply_of_adj R
          (hadj_iff.mpr ⟨hadj, hanti⟩), dist_boxProd_eq_add hG hbox_conn, hdist_box]
        simp only [shiftedEccentMatrix, Matrix.of_apply, hadj, ↓reduceIte]
      · rw [(G □ boxPower m (pathGraph 2)).eccentMatrix_apply_of_not_adj R
          (fun hp ↦ hadj (hadj_iff.mp hp).1)]
        simp only [shiftedEccentMatrix, Matrix.of_apply, hadj, ↓reduceIte]
    · have hnot : ¬ (G □ boxPower m (pathGraph 2)).eccentricGraph.Adj (u, h) (v, g) :=
        fun hp ↦ hanti (hadj_iff.mp hp).2
      rw [(G □ boxPower m (pathGraph 2)).eccentMatrix_apply_of_not_adj R hnot]
      simp [hypercubeAntidiag, hanti]

/-- Invertibility of `(G □ boxPower m (pathGraph 2)).eccentMatrix R` is equivalent to
invertibility of `shiftedEccentMatrix G m R`. -/
theorem isUnit_eccentMatrix_boxProd_boxPower_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (m : ℕ) (R : Type*) [CommRing R] :
    IsUnit ((G □ boxPower m (pathGraph 2)).eccentMatrix R) ↔
      IsUnit (shiftedEccentMatrix G m R) := by
  rw [eccentMatrix_boxProd_boxPower_pathGraph_two_eq_kronecker hG m R,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
  have hJ : IsUnit ((hypercubeAntidiag m R).det ^ Fintype.card V) :=
    (isUnit_det_hypercubeAntidiag m R).pow _
  have hcard : Fintype.card (Fin m → Fin 2) ≠ 0 := Fintype.card_ne_zero
  exact ⟨fun h ↦ (isUnit_pow_iff hcard).mp (isUnit_of_mul_isUnit_left h),
    fun h ↦ (h.pow _).mul hJ⟩

/-- Invertibility of the shifted star eccentricity matrix `shiftedEccentMatrix T m K` over any
characteristic-zero field `K` (`Verson2.tex:2203-2222`). -/
theorem isUnit_shiftedEccentMatrix_of_isStar {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hStar : T.IsStar) (m : ℕ) (K : Type*) [Field K]
    [CharZero K] :
    IsUnit (shiftedEccentMatrix T m K) := by
  classical
  obtain ⟨c, hc_adj⟩ := isStar_iff_exists_center_adj_iff.mp hStar
  have htop : T.eccentricGraph = ⊤ := hStar.eccentricGraph_eq_top
  let a : K := ((1 + m : ℕ) : K)
  let b : K := ((2 + m : ℕ) : K)
  have ha_ne : a ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : b ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_entry : ∀ u v : V, shiftedEccentMatrix T m K u v =
      if u = v then 0 else if u = c ∨ v = c then a else b := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [shiftedEccentMatrix]
    · have hadj_e : T.eccentricGraph.Adj u v := by rw [htop]; exact huv
      by_cases huc : u = c ∨ v = c
      · have hd1 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr ((hc_adj u v).mpr ⟨huv, huc⟩)
        simp only [shiftedEccentMatrix, Matrix.of_apply, hadj_e, ↓reduceIte, huv, huc, hd1, a]
      · push Not at huc
        have hnot_adj : ¬ T.Adj u v := fun h ↦ by
          rcases (hc_adj u v).mp h with ⟨_, rfl | rfl⟩
          · exact huc.1 rfl
          · exact huc.2 rfl
        have hd_le2 : T.dist u v ≤ 2 := by
          have w1 : T.Adj u c := (hc_adj u c).mpr ⟨huc.1, Or.inr rfl⟩
          have w2 : T.Adj c v := (hc_adj c v).mpr ⟨huc.2.symm, Or.inl rfl⟩
          exact (dist_le (Walk.cons w1 (Walk.cons w2 .nil))).trans_eq rfl
        have hd_ge1 : 1 ≤ T.dist u v := (hStar.1.connected u v).pos_dist_of_ne huv
        have hd_ne1 : T.dist u v ≠ 1 := mt dist_eq_one_iff_adj.mp hnot_adj
        have hd2 : T.dist u v = 2 := by omega
        simp only [shiftedEccentMatrix, Matrix.of_apply, hadj_e, ↓reduceIte, huv,
          huc.1, huc.2, or_self, hd2, b]
  refine isUnit_of_mulVec_eq_zero_imp fun x hx ↦ ?_
  let S : Finset V := Finset.univ.erase c
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne c
  have hS_ne : S.Nonempty := ⟨v₀, Finset.mem_erase.mpr ⟨hv₀_ne, Finset.mem_univ v₀⟩⟩
  have hcard_ne : (S.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  have hrow_c : ∑ v ∈ S, x v = 0 := by
    have hc0 := congrFun hx c
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hA_entry] at hc0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at hc0
    simp only [↓reduceIte, zero_mul, zero_add] at hc0
    have hsum_eq :
        (∑ v ∈ S, (if c = v then 0 else if True ∨ v = c then a else b) * x v) =
          a * ∑ v ∈ S, x v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hcv : c ≠ v := (Finset.mem_erase.mp hv).1.symm
      simp [hcv]
    rw [hsum_eq] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left ha_ne
  have hrow_u : ∀ u ∈ S, b * x u = a * x c := fun u hu ↦ by
    have huc : u ≠ c := (Finset.mem_erase.mp hu).1
    have hu0 := congrFun hx u
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hA_entry] at hu0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at hu0
    have hcu_term : (if u = c then 0 else if u = c ∨ c = c then a else b) * x c = a * x c := by
      simp [huc]
    rw [hcu_term] at hu0
    have hrest : (∑ v ∈ S, (if u = v then 0 else if u = c ∨ v = c then a else b) * x v) =
        b * (∑ v ∈ S, x v) - b * x u := by
      rw [← Finset.add_sum_erase _ _ hu]
      simp only [↓reduceIte, zero_mul, zero_add]
      have heq_b : (∑ v ∈ S.erase u,
          (if u = v then 0 else if u = c ∨ v = c then a else b) * x v) =
          b * ∑ v ∈ S.erase u, x v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvu : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        have hvc : v ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
        simp [hvu, huc, hvc]
      rw [heq_b, ← Finset.add_sum_erase _ _ hu]
      ring
    rw [hrest, hrow_c] at hu0
    linear_combination -hu0
  have hxc0 : x c = 0 := by
    have hsum_b : ∑ u ∈ S, b * x u = ∑ _u ∈ S, a * x c := Finset.sum_congr rfl hrow_u
    rw [← Finset.mul_sum, hrow_c, mul_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hsum_b
    have hca : (S.card : K) * a ≠ 0 := mul_ne_zero hcard_ne ha_ne
    exact (mul_eq_zero.mp hsum_b.symm).resolve_left hca
  ext v
  by_cases hvc : v = c
  · simp [hvc, hxc0]
  · have hvS : v ∈ S := Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩
    have hbv := hrow_u v hvS
    rw [hxc0, mul_zero] at hbv
    exact (mul_eq_zero.mp hbv).resolve_left hb_ne

/-- Invertibility of the shifted `P₄` eccentricity matrix `shiftedEccentMatrix (pathGraph 4) m K`
over any characteristic-zero field `K` (`Verson2.tex:2224-2244`). -/
theorem isUnit_shiftedEccentMatrix_pathGraph_four (m : ℕ) (K : Type*) [Field K]
    [CharZero K] :
    IsUnit (shiftedEccentMatrix (pathGraph 4) m K) := by
  have hp_ne : (2 : K) + (m : K) ≠ 0 := by exact_mod_cast (by omega : 2 + m ≠ 0)
  have hadj : ∀ i j : Fin 4, (pathGraph 4).eccentricGraph.Adj i j ↔
      (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨
      (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) := by
    intro i j
    rw [eccentricGraph_adj, isEccentricTo_pathGraph_iff (by decide),
      isEccentricTo_pathGraph_iff (by decide)]
    fin_cases i <;> fin_cases j <;> decide
  have hdist : ∀ i j : Fin 4, (pathGraph 4).dist i j =
      max i.1 j.1 - min i.1 j.1 := fun i j ↦ by rw [dist_pathGraph]; omega
  refine isUnit_of_mulVec_eq_zero_imp fun x hx ↦ ?_
  have hr0 := congrFun hx 0
  have hr1 := congrFun hx 1
  have hr2 := congrFun hx 2
  have hr3 := congrFun hx 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply,
    shiftedEccentMatrix, Matrix.of_apply, hadj, hdist] at hr0 hr1 hr2 hr3
  norm_num at hr0 hr1 hr2 hr3
  have hx3 : x 3 = 0 := hr1.resolve_left hp_ne
  have hx0 : x 0 = 0 := hr2.resolve_left hp_ne
  rw [hx3, mul_zero, add_zero] at hr0
  rw [hx0, mul_zero, zero_add] at hr3
  have hx2 : x 2 = 0 := (mul_eq_zero.mp hr0).resolve_left hp_ne
  have hx1 : x 1 = 0 := (mul_eq_zero.mp hr3).resolve_left hp_ne
  ext i; fin_cases i <;> assumption

end HypercubeKronecker

/-! ### 3. Lemma 3: Singularity When `T` Is Neither a Star Nor `P₄` -/

section Lemma3

private lemma shiftedEccentMatrix_row_dep_of_not_star_not_p4 {V : Type*} [Fintype V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnot_star : ¬ T.IsStar) (hnot_p4 : ¬ Nonempty (T ≃g pathGraph 4)) (m : ℕ) :
    ∃ c : V → ℚ, (∃ u, c u ≠ 0) ∧ (shiftedEccentMatrix T m ℚ).vecMul c = 0 := by
  classical
  let M : Matrix V V ℚ := Matrix.of fun u v ↦
    if T.eccentricGraph.Adj u v then ((T.dist u v + m : ℕ) : ℚ) else 0
  have hM_eq : shiftedEccentMatrix T m ℚ = M := by
    ext u v
    by_cases h : T.eccentricGraph.Adj u v
    · simp only [shiftedEccentMatrix_apply_of_adj h, M, Matrix.of_apply, h, ↓reduceIte]
    · simp only [shiftedEccentMatrix_apply_of_not_adj h, M, Matrix.of_apply, h, ↓reduceIte]
  rw [hM_eq]
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hdiam_ge3 : 3 ≤ T.diam := by
    by_contra hlt; exact hnot_star ((isStar_iff_diam_le_two_of_isTree hT).mpr (by omega))
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  let p := hT.uniquePath u v
  have hp_path : p.IsPath := hT.uniquePath_isPath u v
  have hp_len : p.length = T.diam := (hT.uniquePath_length_eq_dist u v).trans huv
  have hd_get : ∀ k ≤ p.length, T.dist u (p.getVert k) = k ∧
      T.dist (p.getVert k) v = p.length - k := fun k hk ↦ by
    have h1 : T.dist u (p.getVert k) ≤ k := by
      have ht := dist_le (p.take k); rwa [Walk.take_length, min_eq_left hk] at ht
    have h2 : T.dist (p.getVert k) v ≤ p.length - k := by
      have hd := dist_le (p.drop k); rwa [Walk.drop_length] at hd
    have htri := hT.connected.dist_triangle (u := u) (v := p.getVert k) (w := v)
    omega
  rcases eq_or_ne T.diam 3 with hd3 | hd_ne3
  · -- Case 1 (`Verson2.tex:2184`): `T.diam = 3` and `¬ Nonempty (T ≃g pathGraph 4)`.
    let H := hT.pathSubgraph u v
    have hH : H.IsSubtree := hT.isSubtree_pathSubgraph u v
    have hex_out : ∃ e : V, e ∉ H.verts := by
      by_contra hall_in
      push Not at hall_in
      let isoSub := hp_path.pathGraphIsoToSubgraph
      have hp_sub : p.toSubgraph = H := (hT.pathSubgraph_def u v).symm
      let eqvV : H.verts ≃ V :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, hall_in x⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hiso_T : H.coe ≃g T :=
        { toEquiv := eqvV
          map_rel_iff' := fun {x y} ↦ by
            change T.Adj x.1 y.1 ↔ H.coe.Adj x y
            refine ⟨fun hadj ↦ ?_, fun h ↦ by rw [Subgraph.coe_adj] at h; exact h.adj_sub⟩
            have hd_coe : H.coe.dist x y = T.dist x.1 y.1 := hH.dist_coe hT x y
            rw [dist_eq_one_iff_adj.mpr hadj] at hd_coe
            exact dist_eq_one_iff_adj.mp hd_coe }
      have hlen4 : p.length + 1 = 4 := by omega
      let hp_coe : p.toSubgraph.coe ≃g H.coe := hp_sub ▸ SimpleGraph.Iso.refl
      let hfin_iso : pathGraph (p.length + 1) ≃g pathGraph 4 := hlen4 ▸ SimpleGraph.Iso.refl
      exact hnot_p4 ⟨hiso_T.symm.trans (hp_coe.symm.trans (isoSub.symm.trans hfin_iso))⟩
    obtain ⟨e, he_not_H⟩ := hex_out
    set q := hT.nearestSubtreeVertex hH e
    have hqe_pos : 0 < T.dist e q.1 :=
      (hT.connected e q.1).pos_dist_of_ne fun h ↦ he_not_H (h ▸ q.2)
    have hse_u : T.dist e u = T.dist e q.1 + T.dist q.1 u :=
      hT.nearestSubtreeVertex_spec hH e ⟨u, hT.left_mem_verts_pathSubgraph u v⟩
    have hse_v : T.dist e v = T.dist e q.1 + T.dist q.1 v :=
      hT.nearestSubtreeVertex_spec hH e ⟨v, hT.right_mem_verts_pathSubgraph u v⟩
    have heu_le : T.dist e u ≤ 3 := hd3 ▸ dist_le_diam hed
    have hev_le : T.dist e v ≤ 3 := hd3 ▸ dist_le_diam hed
    have hq_supp : q.1 ∈ p.support := hT.mem_verts_pathSubgraph_iff.mp q.2
    obtain ⟨idx, hidx_eq, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp hq_supp
    have hidx_12 : idx = 1 ∨ idx = 2 := by
      have h0 : idx ≠ 0 := fun h0 ↦ by
        rw [h0, Walk.getVert_zero] at hidx_eq
        rw [← hidx_eq, huv, hd3] at hse_v; omega
      have h3 : idx ≠ 3 := fun h3 ↦ by
        have hl : p.getVert 3 = v := by
          have : 3 = p.length := by omega
          rw [this, Walk.getVert_length]
        rw [h3, hl] at hidx_eq
        have hvu : T.dist v u = 3 := SimpleGraph.dist_comm.trans (huv.trans hd3)
        rw [← hidx_eq, hvu] at hse_u; omega
      omega
    have htwin : ∀ (a u₀ w₀ : V), T.dist a u₀ = 1 → T.dist a w₀ = 2 → T.dist e a = 1 →
        T.dist e w₀ = 3 → T.dist u₀ w₀ = 3 → e ≠ u₀ → T.IsLeaf u₀ →
        ∃ c : V → ℚ, (∃ z, c z ≠ 0) ∧ M.vecMul c = 0 := by
      intro a u₀ w₀ ha_u₀ ha_w₀ he_a he_w₀ hu₀_w₀ he_ne hu₀_leaf
      have he_ecc : T.natEccent e = 3 :=
        le_antisymm (hd3 ▸ ENat.toNat_le_toNat eccent_le_ediam hed)
          (he_w₀ ▸ hT.connected.dist_le_natEccent e w₀)
      have hu₀_ecc : T.natEccent u₀ = 3 :=
        le_antisymm (hd3 ▸ ENat.toNat_le_toNat eccent_le_ediam hed)
          (hu₀_w₀ ▸ hT.connected.dist_le_natEccent u₀ w₀)
      have hadj_ea : T.Adj e a := dist_eq_one_iff_adj.mp he_a
      have hadj_u₀a : T.Adj u₀ a := (dist_eq_one_iff_adj.mp ha_u₀).symm
      have he_leaf : T.IsLeaf e := by
        refine ⟨a, hadj_ea, fun w hew ↦ ?_⟩
        by_contra hwa
        have hdw_le : T.dist w w₀ ≤ 3 := hd3 ▸ dist_le_diam hed
        rcases hT.dist_eq_dist_add_one_of_adj w₀ hew with h1 | h2
        · have h4 := hT.dist_add_dist_le_max w a e w₀
          have d_we : T.dist w e = 1 := dist_eq_one_iff_adj.mpr hew.symm
          have d_ae : T.dist a e = 1 := SimpleGraph.dist_comm.trans he_a
          have d_wa : 2 ≤ T.dist w a := by
            have hp_wa := (hT.connected w a).pos_dist_of_ne hwa
            by_contra hle1
            have hd1 : T.dist w a = 1 := by omega
            let cyc : T.Walk e e :=
              Walk.cons hew (Walk.cons (dist_eq_one_iff_adj.mp hd1) (Walk.cons hadj_ea.symm .nil))
            have hcyc : cyc.IsCycle := by
              rw [Walk.isCycle_iff_isPath_tail_and_le_length]
              refine ⟨?_, by simp [cyc]⟩
              rw [Walk.isPath_def]; simp [cyc, hew.ne.symm, hwa, hadj_ea.ne.symm]
            exact hT.isAcyclic cyc hcyc
          have c0 : T.dist w₀ w = T.dist w w₀ := SimpleGraph.dist_comm
          have c1 : T.dist w₀ e = 3 := SimpleGraph.dist_comm.trans he_w₀
          omega
        · have c1 : T.dist w₀ e = 3 := SimpleGraph.dist_comm.trans he_w₀
          have c2 : T.dist w₀ w = T.dist w w₀ := SimpleGraph.dist_comm
          omega
      have hdist_leaf : ∀ {ℓ : V}, T.IsLeaf ℓ → T.Adj ℓ a → ∀ y : V, y ≠ ℓ →
          T.dist ℓ y = T.dist a y + 1 := fun {ℓ} hℓ hℓa y hyℓ ↦ by
        cases hq_walk : hT.uniquePath ℓ y with
        | nil => exact (hyℓ rfl).elim
        | @cons _ w _ hℓw rest =>
          have hw_eq : w = a := hℓ.eq_of_adj hℓw hℓa
          subst hw_eq
          have hmem : w ∈ (hT.uniquePath ℓ y).support := by
            rw [hq_walk]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
          have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
          have hd1 : T.dist ℓ w = 1 := dist_eq_one_iff_adj.mpr hℓa
          omega
      have hrow_eq : ∀ y : V, M e y = M u₀ y := fun y ↦ by
        dsimp only [M, Matrix.of_apply]
        have hnot_eu : ¬ T.eccentricGraph.Adj e u₀ := by
          rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, he_ecc, hu₀_ecc,
            hdist_leaf he_leaf hadj_ea u₀ he_ne.symm, ha_u₀]
          decide
        by_cases hye : y = e
        · subst hye
          have hn_self : ¬ T.eccentricGraph.Adj y y := T.eccentricGraph.loopless.irrefl y
          have hn_u₀ : ¬ T.eccentricGraph.Adj u₀ y := fun h ↦ hnot_eu h.symm
          simp only [hn_self, hn_u₀, ↓reduceIte]
        · by_cases hyu : y = u₀
          · subst hyu
            have hn_self : ¬ T.eccentricGraph.Adj y y := T.eccentricGraph.loopless.irrefl y
            simp only [hnot_eu, hn_self, ↓reduceIte]
          · have hde : T.dist e y = T.dist u₀ y :=
              (hdist_leaf he_leaf hadj_ea y hye).trans
                (hdist_leaf hu₀_leaf hadj_u₀a y hyu).symm
            have hadj_iff : T.eccentricGraph.Adj e y ↔ T.eccentricGraph.Adj u₀ y := by
              rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min,
                hT.connected.eccentricGraph_adj_iff_dist_eq_min, hde, he_ecc, hu₀_ecc]
            by_cases h : T.eccentricGraph.Adj u₀ y
            · simp only [hadj_iff.mpr h, h, ↓reduceIte, hde]
            · simp only [mt hadj_iff.mp h, h, ↓reduceIte]
      refine ⟨twoRowCoef e u₀ 1 1, ⟨e, by simp [twoRowCoef]⟩, ?_⟩
      ext y
      rw [vecMul_twoRowCoef_apply M he_ne, one_mul, one_mul, hrow_eq y, sub_self, Pi.zero_apply]
    have hp_d : IsDiametricalPath T p :=
      ⟨hp_path, fun h ↦ by rw [h, SimpleGraph.dist_self] at huv; omega,
        hT.uniquePath_length_eq_dist u v, huv, hed⟩
    rcases hidx_12 with rfl | rfl
    · let a₁ := p.getVert 1
      have hq_a₁ : q.1 = a₁ := hidx_eq.symm
      have ha₁_u : T.dist a₁ u = 1 := SimpleGraph.dist_comm.trans (hd_get 1 (by omega)).1
      have ha₁_v : T.dist a₁ v = 2 := by have h := (hd_get 1 (by omega)).2; dsimp [a₁]; omega
      rw [hq_a₁] at hqe_pos
      rw [hq_a₁, ha₁_u] at hse_u
      rw [hq_a₁, ha₁_v] at hse_v
      exact htwin a₁ u v ha₁_u ha₁_v (by omega) (by omega) (huv.trans hd3)
        (fun h ↦ he_not_H (h ▸ hT.left_mem_verts_pathSubgraph u v))
        (hT.isLeaf_of_isEccentricTo (hp_d.reverse.isEccentricPath hT.connected).2.1)
    · let a₂ := p.getVert 2
      have hq_a₂ : q.1 = a₂ := hidx_eq.symm
      have ha₂_u : T.dist a₂ u = 2 := SimpleGraph.dist_comm.trans (hd_get 2 (by omega)).1
      have ha₂_v : T.dist a₂ v = 1 := by have h := (hd_get 2 (by omega)).2; dsimp [a₂]; omega
      rw [hq_a₂] at hqe_pos
      rw [hq_a₂, ha₂_u] at hse_u
      rw [hq_a₂, ha₂_v] at hse_v
      exact htwin a₂ v u ha₂_v ha₂_u (by omega) (by omega)
        (SimpleGraph.dist_comm.trans (huv.trans hd3))
        (fun h ↦ he_not_H (h ▸ hT.right_mem_verts_pathSubgraph u v))
        (hT.isLeaf_of_isEccentricTo (hp_d.isEccentricPath hT.connected).2.1)
  · rcases eq_or_ne T.diam 4 with hd4 | hd_ne4
    · -- Case 2 (`Verson2.tex:2186-2189`): `T.diam = 4`.
      have hp4 : p.length = 4 := hp_len.trans hd4
      let c := p.getVert 2
      have hcu : T.dist c u = 2 := SimpleGraph.dist_comm.trans (hd_get 2 (by omega)).1
      have hcv : T.dist c v = 2 := by have h := (hd_get 2 (by omega)).2; dsimp [c]; omega
      let H := hT.pathSubgraph u v
      have hH : H.IsSubtree := hT.isSubtree_pathSubgraph u v
      have hz0 : T.dist (p.getVert 0) c = 2 := by
        rw [Walk.getVert_zero, SimpleGraph.dist_comm]; exact hcu
      have hz1 : T.dist (p.getVert 1) c = 1 :=
        dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (i := 1) (by omega))
      have hz2 : T.dist (p.getVert 2) c = 0 := SimpleGraph.dist_self
      have hz3 : T.dist (p.getVert 3) c = 1 :=
        dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (i := 2) (by omega)).symm
      have hz4 : T.dist (p.getVert 4) c = 2 := by
        have hl : p.getVert 4 = v := by rw [← hp4, Walk.getVert_length]
        rw [hl, SimpleGraph.dist_comm]; exact hcv
      have hy_ecc_eq : ∀ y : V, T.dist y c ≤ 2 ∧ T.natEccent y = T.dist y c + 2 := fun y ↦ by
        set z := hT.nearestSubtreeVertex hH y
        obtain ⟨idx, hidx_eq, hidx_le⟩ :=
          Walk.mem_support_iff_exists_getVert.mp (hT.mem_verts_pathSubgraph_iff.mp z.2)
        have hsu : T.dist y u = T.dist y z.1 + T.dist z.1 u :=
          hT.nearestSubtreeVertex_spec hH y ⟨u, hT.left_mem_verts_pathSubgraph u v⟩
        have hsv : T.dist y v = T.dist y z.1 + T.dist z.1 v :=
          hT.nearestSubtreeVertex_spec hH y ⟨v, hT.right_mem_verts_pathSubgraph u v⟩
        have hsc : T.dist y c = T.dist y z.1 + T.dist z.1 c :=
          hT.nearestSubtreeVertex_spec hH y
            ⟨c, hT.mem_verts_pathSubgraph_iff.mpr (Walk.getVert_mem_support p 2)⟩
        have hyu_le : T.dist y u ≤ 4 := hd4 ▸ dist_le_diam hed
        have hyv_le : T.dist y v ≤ 4 := hd4 ▸ dist_le_diam hed
        have hecc := hT.natEccent_eq_max_dist_of_dist_eq_diam huv y
        have hzu : T.dist z.1 u = idx := by
          rw [← hidx_eq, SimpleGraph.dist_comm]; exact (hd_get idx hidx_le).1
        have hzv : T.dist z.1 v = 4 - idx := by
          rw [← hidx_eq, (hd_get idx hidx_le).2, hp4]
        have hidx_cases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by omega
        rcases hidx_cases with rfl | rfl | rfl | rfl | rfl
        · have hzc : T.dist z.1 c = 2 := by rw [← hidx_eq]; exact hz0
          omega
        · have hzc : T.dist z.1 c = 1 := by rw [← hidx_eq]; exact hz1
          omega
        · have hzc : T.dist z.1 c = 0 := by rw [← hidx_eq]; exact hz2
          omega
        · have hzc : T.dist z.1 c = 1 := by rw [← hidx_eq]; exact hz3
          omega
        · have hzc : T.dist z.1 c = 2 := by rw [← hidx_eq]; exact hz4
          omega
      let N : Finset V := Finset.univ.filter (T.Adj c)
      let a₁ := p.getVert 1
      let a₃ := p.getVert 3
      have ha₁N : a₁ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (p.adj_getVert_succ (i := 1) (by omega)).symm⟩
      have ha₃N : a₃ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        p.adj_getVert_succ (i := 2) (by omega)⟩
      have ha₁_ne_a₃ : a₁ ≠ a₃ := fun h ↦ by
        have d1 := (hd_get 1 (by omega)).1; have d3 := (hd_get 3 (by omega)).1
        dsimp [a₁, a₃] at h; rw [h] at d1; omega
      have hN_card : 2 ≤ N.card := Finset.one_lt_card.mpr ⟨a₁, ha₁N, a₃, ha₃N, ha₁_ne_a₃⟩
      have hc_not_N : c ∉ N := fun h ↦ T.loopless.irrefl c (Finset.mem_filter.mp h).2
      have hc_ecc : T.natEccent c = 2 := by
        have := (hy_ecc_eq c).2; rwa [SimpleGraph.dist_self, zero_add] at this
      have hq_ecc : ∀ q ∈ N, T.natEccent q = 3 := fun q hq ↦ by
        have := (hy_ecc_eq q).2
        rwa [dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp hq).2.symm] at this
      let ra : ℚ := ((2 + m : ℕ) : ℚ)
      let rb : ℚ := ((N.card - 1 : ℕ) : ℚ) * ((3 + m : ℕ) : ℚ)
      have ha₁_ne_c : a₁ ≠ c := fun h ↦ hc_not_N (h ▸ ha₁N)
      have hcoef_a₁ : finsetSubCoef N c ra rb a₁ ≠ 0 := by
        simp only [finsetSubCoef, ha₁_ne_c, ha₁N, ↓reduceIte]
        exact Nat.cast_ne_zero.mpr (by omega)
      refine ⟨finsetSubCoef N c ra rb, ⟨a₁, hcoef_a₁⟩, ?_⟩
      ext y
      rw [vecMul_finsetSubCoef_apply M hc_not_N, Pi.zero_apply]
      dsimp only [M, Matrix.of_apply]
      obtain ⟨hyc_le, hy_ecc⟩ := hy_ecc_eq y
      have hcy_eq : T.dist c y = T.dist y c := SimpleGraph.dist_comm
      rcases lt_or_eq_of_le hyc_le with hlt2 | heq2
      · have hnot_c : ¬ T.eccentricGraph.Adj c y := by
          rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, hc_ecc, hy_ecc, hcy_eq]; omega
        have hnot_q : ∀ q ∈ N, ¬ T.eccentricGraph.Adj q y := fun q hq ↦ by
          rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, hq_ecc q hq, hy_ecc]
          have htri := hT.connected.dist_triangle (u := q) (v := c) (w := y)
          have hqc : T.dist q c = 1 :=
            dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp hq).2.symm
          omega
        have hsum0 : (∑ q ∈ N, ra * if T.eccentricGraph.Adj q y then ((T.dist q y + m : ℕ) : ℚ)
            else 0) = 0 := Finset.sum_eq_zero fun q hq ↦ by
          simp only [hnot_q q hq, ↓reduceIte, mul_zero]
        simp only [hsum0, hnot_c, ↓reduceIte, mul_zero, sub_self]
      · have hadj_c : T.eccentricGraph.Adj c y := by
          rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, hc_ecc, hy_ecc, hcy_eq, heq2]; decide
        cases hup : hT.uniquePath c y with
        | nil => exfalso; have := SimpleGraph.dist_self (G := T) (v := c); omega
        | @cons _ q₀ _ hcq₀ rest =>
          have hq₀N : q₀ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq₀⟩
          have hq₀_mem : q₀ ∈ (hT.uniquePath c y).support := by
            rw [hup]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
          have hq₀_add := hT.dist_add_dist_eq_of_mem_uniquePath_support hq₀_mem
          have hcq₀_d : T.dist c q₀ = 1 := dist_eq_one_iff_adj.mpr hcq₀
          have hq₀y_d : T.dist q₀ y = 1 := by omega
          have hnot_q₀ : ¬ T.eccentricGraph.Adj q₀ y := by
            rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, hq_ecc q₀ hq₀N, hy_ecc, heq2,
              hq₀y_d]
            decide
          have hother_q : ∀ q ∈ N.erase q₀, T.dist q y = 3 ∧ T.eccentricGraph.Adj q y := by
            intro q hq
            have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
            have hqN : q ∈ N := Finset.mem_of_mem_erase hq
            have hcq : T.Adj c q := (Finset.mem_filter.mp hqN).2
            have hqy_eq3 : T.dist q y = 3 := by
              rcases hT.dist_eq_dist_add_one_of_adj y hcq with h1 | h2
              · exfalso
                have hqy1 : T.dist q y = 1 := by rw [SimpleGraph.dist_comm]; omega
                let w2 : T.Walk c y := Walk.cons hcq (Walk.cons (dist_eq_one_iff_adj.mp hqy1) .nil)
                have hw2_path : w2.IsPath := by
                  rw [Walk.isPath_def]
                  have hcy_ne : c ≠ y := fun h ↦ by rw [h, SimpleGraph.dist_self] at heq2; omega
                  simp [w2, hcq.ne, (dist_eq_one_iff_adj.mp hqy1).ne, hcy_ne]
                have hw2_eq : w2 = hT.uniquePath c y := hT.uniquePath_eq_of_isPath hw2_path
                rw [hup] at hw2_eq
                exact hq_ne (by simpa [w2] using congrArg (fun w ↦ w.getVert 1) hw2_eq)
              · rw [SimpleGraph.dist_comm]; omega
            refine ⟨hqy_eq3, ?_⟩
            rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, hq_ecc q hqN, hy_ecc, heq2,
              hqy_eq3]
            decide
          rw [← Finset.add_sum_erase _ _ hq₀N]
          simp only [hnot_q₀, ↓reduceIte, mul_zero, zero_add, hadj_c, hcy_eq, heq2]
          have hsum_er : (∑ q ∈ N.erase q₀,
              ra * if T.eccentricGraph.Adj q y then ((T.dist q y + m : ℕ) : ℚ) else 0) =
              ((N.card - 1 : ℕ) : ℚ) * (ra * ((3 + m : ℕ) : ℚ)) := by
            have hcongr : (∑ q ∈ N.erase q₀,
                ra * if T.eccentricGraph.Adj q y then ((T.dist q y + m : ℕ) : ℚ) else 0) =
                ∑ _q ∈ N.erase q₀, ra * ((3 + m : ℕ) : ℚ) :=
              Finset.sum_congr rfl fun q hq ↦ by
                obtain ⟨hdq, hadjq⟩ := hother_q q hq
                simp only [hadjq, ↓reduceIte, hdq]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hq₀N, nsmul_eq_mul]
          rw [hsum_er]
          dsimp [ra, rb]
          ring
    · -- Case 3 (`Verson2.tex:2190-2192`): `5 ≤ T.diam`.
      have hd5 : 5 ≤ T.diam := by omega
      rcases hp1 : p with _ | ⟨h01, _ | ⟨h12, p2⟩⟩
      · rw [hp1] at hp_len; simp at hp_len; omega
      · rw [hp1] at hp_len; simp at hp_len; omega
      · rename_i a₁ a₂
        have ha₁_eq : p.getVert 1 = a₁ := by rw [hp1]; rfl
        have ha₂_eq : p.getVert 2 = a₂ := by simp [hp1]
        have hp2_len : p2.length = T.diam - 2 := by
          have hp_copy := hp_len
          rw [hp1] at hp_copy; simp only [Walk.length_cons] at hp_copy; omega
        have ha₁_u : T.dist u a₁ = 1 := by rw [← ha₁_eq]; exact (hd_get 1 (by omega)).1
        have ha₂_u : T.dist u a₂ = 2 := by rw [← ha₂_eq]; exact (hd_get 2 (by omega)).1
        have ha₁_ecc : T.natEccent a₁ = T.diam - 1 := by
          rw [hT.natEccent_eq_max_dist_of_dist_eq_diam huv a₁, SimpleGraph.dist_comm, ha₁_u]
          have hv1 := (hd_get 1 (by omega)).2; rw [ha₁_eq, hp_len] at hv1; omega
        have ha₂_ecc : T.natEccent a₂ = T.diam - 2 := by
          rw [hT.natEccent_eq_max_dist_of_dist_eq_diam huv a₂, SimpleGraph.dist_comm, ha₂_u]
          have hv2 := (hd_get 2 (by omega)).2; rw [ha₂_eq, hp_len] at hv2; omega
        let H := hT.pathSubgraph u v
        have hH : H.IsSubtree := hT.isSubtree_pathSubgraph u v
        have ha₁_H : a₁ ∈ H.verts := by
          rw [← ha₁_eq]; exact hT.mem_verts_pathSubgraph_iff.mpr (Walk.getVert_mem_support p 1)
        have ha₂_H : a₂ ∈ H.verts := by
          rw [← ha₂_eq]; exact hT.mem_verts_pathSubgraph_iff.mpr (Walk.getVert_mem_support p 2)
        have hdist_ge3 : ∀ idx, 3 ≤ idx → idx ≤ p.length →
            T.dist (p.getVert idx) a₁ = idx - 1 ∧ T.dist (p.getVert idx) a₂ = idx - 2 := by
          intro idx h3 hle
          have hget2 : p2.getVert (idx - 2) = p.getVert idx := by
            obtain ⟨r, rfl⟩ : ∃ r, idx = r + 2 := ⟨idx - 2, by omega⟩
            rw [hp1]; rfl
          have hget1 : (Walk.cons h12 p2).getVert (idx - 1) = p.getVert idx := by
            obtain ⟨r, rfl⟩ : ∃ r, idx = r + 1 := ⟨idx - 1, by omega⟩
            rw [hp1]; rfl
          have hub2 : T.dist a₂ (p.getVert idx) ≤ idx - 2 := by
            rw [← hget2]
            have ht := dist_le (p2.take (idx - 2))
            rwa [Walk.take_length, min_eq_left (by omega)] at ht
          have hub1 : T.dist a₁ (p.getVert idx) ≤ idx - 1 := by
            rw [← hget1]
            have ht := dist_le ((Walk.cons h12 p2).take (idx - 1))
            rwa [Walk.take_length, Walk.length_cons, min_eq_left (by omega)] at ht
          have hzu := (hd_get idx hle).1
          have ht1 := hT.connected.dist_triangle (u := u) (v := a₁) (w := p.getVert idx)
          have ht2 := hT.connected.dist_triangle (u := u) (v := a₂) (w := p.getVert idx)
          have hc1 : T.dist (p.getVert idx) a₁ = T.dist a₁ (p.getVert idx) := SimpleGraph.dist_comm
          have hc2 : T.dist (p.getVert idx) a₂ = T.dist a₂ (p.getVert idx) := SimpleGraph.dist_comm
          omega
        let r₁ : ℚ := ((T.diam - 2 + m : ℕ) : ℚ)
        let r₂ : ℚ := ((T.diam - 1 + m : ℕ) : ℚ)
        have hrow_prop : ∀ y : V, r₁ * M a₁ y = r₂ * M a₂ y := fun y ↦ by
          dsimp only [M, Matrix.of_apply]
          set z := hT.nearestSubtreeVertex hH y
          obtain ⟨idx, hidx_eq, hidx_le⟩ :=
            Walk.mem_support_iff_exists_getVert.mp (hT.mem_verts_pathSubgraph_iff.mp z.2)
          have hsu : T.dist y u = T.dist y z.1 + T.dist z.1 u :=
            hT.nearestSubtreeVertex_spec hH y ⟨u, hT.left_mem_verts_pathSubgraph u v⟩
          have hsv : T.dist y v = T.dist y z.1 + T.dist z.1 v :=
            hT.nearestSubtreeVertex_spec hH y ⟨v, hT.right_mem_verts_pathSubgraph u v⟩
          have hs1 : T.dist y a₁ = T.dist y z.1 + T.dist z.1 a₁ :=
            hT.nearestSubtreeVertex_spec hH y ⟨a₁, ha₁_H⟩
          have hs2 : T.dist y a₂ = T.dist y z.1 + T.dist z.1 a₂ :=
            hT.nearestSubtreeVertex_spec hH y ⟨a₂, ha₂_H⟩
          have hyu_le : T.dist y u ≤ T.diam := dist_le_diam hed
          have hyv_le : T.dist y v ≤ T.diam := dist_le_diam hed
          have hy_ecc := hT.natEccent_eq_max_dist_of_dist_eq_diam huv y
          have hzu : T.dist z.1 u = idx := by
            rw [← hidx_eq, SimpleGraph.dist_comm]; exact (hd_get idx hidx_le).1
          have hzv : T.dist z.1 v = T.diam - idx := by
            rw [← hidx_eq, (hd_get idx hidx_le).2, hp_len]
          have hc1 : T.dist a₁ y = T.dist y a₁ := SimpleGraph.dist_comm
          have hc2 : T.dist a₂ y = T.dist y a₂ := SimpleGraph.dist_comm
          rcases lt_or_ge idx 3 with hlt3 | hge3
          · have h012 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
            rcases h012 with rfl | rfl | rfl
            · have dz1 : T.dist z.1 a₁ = 1 := by rw [← hidx_eq, Walk.getVert_zero]; exact ha₁_u
              have dz2 : T.dist z.1 a₂ = 2 := by rw [← hidx_eq, Walk.getVert_zero]; exact ha₂_u
              have hn1 : ¬ T.eccentricGraph.Adj a₁ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₁_ecc, hy_ecc, hc1]; omega
              have hn2 : ¬ T.eccentricGraph.Adj a₂ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₂_ecc, hy_ecc, hc2]; omega
              simp only [hn1, hn2, ↓reduceIte, mul_zero]
            · have dz1 : T.dist z.1 a₁ = 0 := by rw [← hidx_eq, ha₁_eq, SimpleGraph.dist_self]
              have dz2 : T.dist z.1 a₂ = 1 := by
                rw [← hidx_eq, ha₁_eq]; exact dist_eq_one_iff_adj.mpr h12
              have hn1 : ¬ T.eccentricGraph.Adj a₁ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₁_ecc, hy_ecc, hc1]; omega
              have hn2 : ¬ T.eccentricGraph.Adj a₂ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₂_ecc, hy_ecc, hc2]; omega
              simp only [hn1, hn2, ↓reduceIte, mul_zero]
            · have dz1 : T.dist z.1 a₁ = 1 := by
                rw [← hidx_eq, ha₂_eq]; exact dist_eq_one_iff_adj.mpr h12.symm
              have dz2 : T.dist z.1 a₂ = 0 := by rw [← hidx_eq, ha₂_eq, SimpleGraph.dist_self]
              have hn1 : ¬ T.eccentricGraph.Adj a₁ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₁_ecc, hy_ecc, hc1]; omega
              have hn2 : ¬ T.eccentricGraph.Adj a₂ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₂_ecc, hy_ecc, hc2]; omega
              simp only [hn1, hn2, ↓reduceIte, mul_zero]
          · obtain ⟨dz1, dz2⟩ := hdist_ge3 idx hge3 hidx_le
            rw [hidx_eq] at dz1 dz2
            by_cases heq_d : T.dist y z.1 + idx = T.diam
            · have hy1 : T.eccentricGraph.Adj a₁ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₁_ecc, hy_ecc, hc1]; omega
              have hy2 : T.eccentricGraph.Adj a₂ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₂_ecc, hy_ecc, hc2]; omega
              have hd_a1 : T.dist a₁ y = T.diam - 1 := by omega
              have hd_a2 : T.dist a₂ y = T.diam - 2 := by omega
              simp only [hy1, hy2, ↓reduceIte, hd_a1, hd_a2, r₁, r₂]
              ring
            · have hn1 : ¬ T.eccentricGraph.Adj a₁ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₁_ecc, hy_ecc, hc1]; omega
              have hn2 : ¬ T.eccentricGraph.Adj a₂ y := by
                rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, ha₂_ecc, hy_ecc, hc2]; omega
              simp only [hn1, hn2, ↓reduceIte, mul_zero]
        have hr₁_ne : r₁ ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine ⟨twoRowCoef a₁ a₂ r₁ r₂, ⟨a₁, by simp [twoRowCoef, hr₁_ne]⟩, ?_⟩
        ext y
        rw [vecMul_twoRowCoef_apply M h12.ne, hrow_prop y, sub_self, Pi.zero_apply]

/-- **Lemma 3** (`\label{lem:P2sBoxStar}`, `Verson2.tex:2166-2169`, determinant form): if `T` is a
nontrivial finite tree that is neither a star nor isomorphic to `pathGraph 4`, then for every
`m : ℕ` and commutative ring `R`, `det ((T □ boxPower m (pathGraph 2)).eccentMatrix R) = 0`. -/
theorem det_eccentMatrix_boxProd_boxPower_pathGraph_two_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnot_star : ¬ T.IsStar) (hnot_p4 : ¬ Nonempty (T ≃g pathGraph 4)) (m : ℕ)
    (R : Type*) [CommRing R] :
    ((T □ boxPower m (pathGraph 2)).eccentMatrix R).det = 0 := by
  rw [eccentMatrix_boxProd_boxPower_pathGraph_two_eq_kronecker hT.connected m R,
    Matrix.det_kronecker,
    det_shiftedEccentMatrix_eq_zero_of_rat_vecMul T m
      (shiftedEccentMatrix_row_dep_of_not_star_not_p4 hT hnot_star hnot_p4 m) R,
    zero_pow Fintype.card_ne_zero, zero_mul]

/-- **Lemma 3** (`\label{lem:P2sBoxStar}`, `Verson2.tex:2166-2169`, non-invertibility form): if `T`
is a nontrivial finite tree that is neither a star nor isomorphic to `pathGraph 4`, then for every
`m : ℕ` and nontrivial commutative ring `R`, `(T □ boxPower m (pathGraph 2)).eccentMatrix R` is not
invertible. -/
theorem not_isUnit_eccentMatrix_boxProd_boxPower_pathGraph_two {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnot_star : ¬ T.IsStar) (hnot_p4 : ¬ Nonempty (T ≃g pathGraph 4)) (m : ℕ)
    (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsUnit ((T □ boxPower m (pathGraph 2)).eccentMatrix R) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    det_eccentMatrix_boxProd_boxPower_pathGraph_two_eq_zero hT hnot_star hnot_p4 m R]
  exact not_isUnit_zero

end Lemma3

end Papers.arxiv_2309_06338
