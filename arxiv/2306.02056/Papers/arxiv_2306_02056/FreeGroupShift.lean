module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Naryshkin, Andrea Vaccaro,
   "Hyperfiniteness and Borel asymptotic dimension of boundary actions of hyperbolic groups",
   arXiv:2306.02056, https://arxiv.org/abs/2306.02056, DOI:
   https://doi.org/10.1007/s00208-024-03075-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.VirtuallyFreeTree
public import Papers.arxiv_2306_02056.TailBound

/-!
# Free-Group Boundary Shift Identity and Tree Cayley Graphs

This module formalizes the tree Cayley graph discussion (`\label{eq:shift}`) from Section 4 of
Petr Naryshkin and Andrea Vaccaro, *Hyperfiniteness and Borel asymptotic dimension of
boundary actions of hyperbolic groups* (`arXiv:2306.02056`), under standard Lean axioms inside
`namespace Papers.«arxiv-2306.02056»`:

1. For any group `G` and finite symmetric generating set `S` whose Cayley graph
   `SimpleGraph.mulCayley S` is a tree with `(1 : G) ∉ S`:
   - `subsingleton_cayleyCGRSet_of_isTree`: `cayleyCGRSet hS hG x η` has at most one element.
   - `boundaryTypeMap_smul_eq_shift_or_of_isTree`: every `g ∈ S` and `η : CayleyBoundary hS hG`
     satisfy $\sigma_{g\eta} = s(\sigma_\eta)$ or $\sigma_\eta = s(\sigma_{g\eta})$.
   - `pathEDist_schreierGraph_eq_of_isTree` and `orbitRel_iff_shiftTailEquiv_of_isTree`:
     `boundaryTypeMap hS hG` is an isometric embedding from the Schreier graph metric to
     `(PiNat.shiftFunctionalGraph S).pathEDist`, reducing orbit equivalence to tail equivalence.
2. Specialization to `FreeGroup (Fin 2)` with `freeGroupFin2ReducedGenSet = {a, b, a⁻¹, b⁻¹}`
   (`isTree_mulCayley_freeGroupFin2`, `boundaryTypeMap_freeGroupFin2_smul_eq_shift_or`,
   `pathEDist_schreierGraph_freeGroupFin2_eq`, `orbitRel_freeGroupFin2_iff_shiftTailEquiv`).

## Main declarations

- `Papers.«arxiv-2306.02056».subsingleton_cayleyCGRSet_of_isTree`,
  `Papers.«arxiv-2306.02056».boundaryTypeMap_smul_eq_shift_or_of_isTree`,
  `Papers.«arxiv-2306.02056».pathEDist_schreierGraph_eq_of_isTree`,
  `Papers.«arxiv-2306.02056».orbitRel_iff_shiftTailEquiv_of_isTree`
- `Papers.«arxiv-2306.02056».freeGroupFin2ReducedGenSet`,
  `Papers.«arxiv-2306.02056».isFinSymmGen_freeGroupFin2ReducedGenSet`,
  `Papers.«arxiv-2306.02056».one_notMem_freeGroupFin2ReducedGenSet`,
  `Papers.«arxiv-2306.02056».isTree_mulCayley_freeGroupFin2`
- `Papers.«arxiv-2306.02056».boundaryTypeMap_freeGroupFin2_smul_eq_shift_or`,
  `Papers.«arxiv-2306.02056».pathEDist_schreierGraph_freeGroupFin2_eq`,
  `Papers.«arxiv-2306.02056».orbitRel_freeGroupFin2_iff_shiftTailEquiv`

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{S.main}`):
- Free group $\mathbb{F}_2$ discussion and `\label{eq:shift}` (lines 516–526):
  `freeGroupFin2ReducedGenSet`, `isTree_mulCayley_freeGroupFin2`,
  `subsingleton_cayleyCGRSet_of_isTree`, `boundaryTypeMap_freeGroupFin2_smul_eq_shift_or`,
  `pathEDist_schreierGraph_freeGroupFin2_eq`, `orbitRel_freeGroupFin2_iff_shiftTailEquiv`.

-/

public section

open Descriptive Filter Function MeasureTheory Set SimpleGraph TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2306_02056

section TreeCayleyShift

private lemma isPath_of_forall_getVert_ne_add_two {V : Type*} {Γ : SimpleGraph V}
    (hT : Γ.IsTree) :
    ∀ {u v : V} (p : Γ.Walk u v),
      (∀ i : ℕ, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)) → p.IsPath
  | _, _, p, hnb => by
    rw [hT.isAcyclic.isPath_iff_isChain]
    induction p with
    | nil => simp
    | @cons u v w hadj q ih =>
      cases q with
      | nil => simp
      | @cons _ z _ hadj₂ r =>
        rw [Walk.edges_cons, Walk.edges_cons, List.isChain_cons_cons]
        refine ⟨fun heq ↦ ?_, ih fun i hi ↦ ?_⟩
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨huv, _⟩ | ⟨huz, _⟩
          · exact hadj.ne huv
          · exact hnb 0 (by simp) (by simpa using huz)
        · simpa [Walk.getVert_cons_succ] using hnb (i + 1) (by rw [Walk.length_cons]; omega)

private lemma isGeodesic_of_isPath {V : Type*} {Γ : SimpleGraph V} (hT : Γ.IsTree)
    {u v : V} {p : Γ.Walk u v} (hp : p.IsPath) : p.IsGeodesic := by
  obtain ⟨q, hq_len⟩ := (hT.connected u v).exists_walk_length_eq_dist
  have hq_geo : q.IsGeodesic := Walk.isGeodesic_iff.mpr hq_len
  obtain ⟨_, _, huniq⟩ := hT.existsUnique_path u v
  have hpq : p = q := (huniq p hp).trans (huniq q hq_geo.isPath).symm
  rwa [hpq]

private lemma isRipsHyperbolicWith_zero_of_isTree {V : Type*} {Γ : SimpleGraph V}
    (hT : Γ.IsTree) : Γ.IsRipsHyperbolicWith 0 := by
  classical
  rw [SimpleGraph.isRipsHyperbolicWith_iff]
  refine ⟨hT.connected, fun x y z p₁ p₂ p₃ hp₁ hp₂ hp₃ w hw ↦ ?_⟩
  let q := (p₂.append p₃).toPath
  obtain ⟨_, _, huniq⟩ := hT.existsUnique_path x y
  have hpq : p₁ = q.1 := (huniq p₁ hp₁.isPath).trans (huniq q.1 q.2).symm
  rw [hpq] at hw
  have hsub := Walk.support_toPath_subset_support (p₂.append p₃) hw
  have happ : w ∈ p₂.support ∨ w ∈ p₃.support :=
    (by simpa [Walk.support_append] using hsub :
      w ∈ p₂.support ∨ w ∈ p₃.support.tail).imp_right List.mem_of_mem_tail
  exact ⟨w, happ, by simp⟩

/-- In a tree Cayley graph `(SimpleGraph.mulCayley S).IsTree`, every `cayleyCGRSet hS hG x η`
contains at most one combinatorial geodesic ray (`main.tex` lines 517–518). -/
theorem subsingleton_cayleyCGRSet_of_isTree {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (hT : (SimpleGraph.mulCayley S).IsTree) (x : G)
    (η : CayleyBoundary hS hG) : (cayleyCGRSet hS hG x η).Subsingleton := by
  intro γ₁ h₁ γ₂ h₂
  obtain ⟨hγ₁, hx₁, hlim₁⟩ := mem_cayleyCGRSet_iff.mp h₁
  obtain ⟨hγ₂, hx₂, hlim₂⟩ := mem_cayleyCGRSet_iff.mp h₂
  obtain ⟨C, hC⟩ := (cayleyRayLimit_eq_iff_bdd_dist hS hG hγ₁ hγ₂).mp (hlim₁.trans hlim₂.symm)
  ext n
  let M : ℕ := n + C + 1
  have hrips := isRipsHyperbolicWith_zero_of_isTree hT
  have hrM : (SimpleGraph.mulCayley S).Reachable (γ₂ M) (γ₁ M) := hT.connected _ _
  obtain ⟨p₃, hp₃_len⟩ := hrM.exists_walk_length_eq_dist
  have hp₃ : p₃.IsGeodesic := Walk.isGeodesic_iff.mpr hp₃_len
  let p₁ : (SimpleGraph.mulCayley S).Walk x (γ₁ M) :=
    (hγ₁.walk 0 M).copy hx₁ (congrArg γ₁ (Nat.zero_add M))
  let p₂ : (SimpleGraph.mulCayley S).Walk x (γ₂ M) :=
    (hγ₂.walk 0 M).copy hx₂ (congrArg γ₂ (Nat.zero_add M))
  have hp₁ : p₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₁.walk_length, ← hx₁,
      hγ₁.dist_of_le (Nat.zero_le M), Nat.sub_zero]
  have hp₂ : p₂.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₂.walk_length, ← hx₂,
      hγ₂.dist_of_le (Nat.zero_le M), Nat.sub_zero]
  have hwn : γ₁ n ∈ p₁.support := by
    rw [Walk.support_copy]
    simpa using hγ₁.mem_support_walk 0 M (by omega : n ≤ M)
  obtain ⟨u, hu, hdu⟩ := (SimpleGraph.isRipsHyperbolicWith_iff.mp hrips).2 hp₁ hp₂ hp₃ (γ₁ n) hwn
  have hu_eq : γ₁ n = u := hT.connected.dist_eq_zero_iff.mp (Nat.le_zero.mp hdu)
  rw [← hu_eq] at hu
  rcases hu with hu₂ | hu₃
  · rw [Walk.support_copy] at hu₂
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hu₂
    have hk_le : k ≤ M := by rw [Walk.length_support, hγ₂.walk_length] at hk_lt; omega
    have hγ₂k : γ₂ k = γ₁ n := by
      rw [← Nat.zero_add k, ← hγ₂.walk_getVert 0 M hk_le,
        (hγ₂.walk 0 M).getVert_eq_support_getElem (by rw [hγ₂.walk_length]; exact hk_le)]
      exact hk_eq
    have hd1 : (SimpleGraph.mulCayley S).dist x (γ₁ n) = n := by
      rw [← hx₁, hγ₁.dist_of_le (Nat.zero_le n), Nat.sub_zero]
    have hd2 : (SimpleGraph.mulCayley S).dist x (γ₂ k) = k := by
      rw [← hx₂, hγ₂.dist_of_le (Nat.zero_le k), Nat.sub_zero]
    have hnk : n = k := by rw [← hd1, ← hγ₂k, hd2]
    exact hγ₂k.symm.trans (congrArg γ₂ hnk.symm)
  · exfalso
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hu₃
    have hk_le : k ≤ p₃.length := by rw [Walk.length_support] at hk_lt; omega
    have hdk : (SimpleGraph.mulCayley S).dist (γ₁ n) (γ₁ M) = p₃.length - k := by
      rw [← hk_eq, ← p₃.getVert_eq_support_getElem hk_le]
      simpa using hp₃.dist_getVert hk_le le_rfl
    have hdnM : (SimpleGraph.mulCayley S).dist (γ₁ n) (γ₁ M) = M - n :=
      hγ₁.dist_of_le (by omega : n ≤ M)
    have hC_M : (SimpleGraph.mulCayley S).dist (γ₂ M) (γ₁ M) ≤ C := by
      rw [SimpleGraph.dist_comm]; exact hC M
    omega

/-- **Tree Cayley boundary shift identity (`\label{eq:shift}`, `main.tex` lines 519–523)**:
if `SimpleGraph.mulCayley S` is a tree with `1 ∉ S`, then every `g ∈ S` and
`η : CayleyBoundary hS hG` satisfy either $\sigma_{g\eta} = s(\sigma_\eta)$ or
$\sigma_\eta = s(\sigma_{g\eta})$. -/
theorem boundaryTypeMap_smul_eq_shift_or_of_isTree {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (hT : (SimpleGraph.mulCayley S).IsTree) (h1 : (1 : G) ∉ S)
    (η : CayleyBoundary hS hG) {g : G} (hg : g ∈ S) :
    boundaryTypeMap hS hG (g • η) = PiNat.shift (boundaryTypeMap hS hG η) ∨
      boundaryTypeMap hS hG η = PiNat.shift (boundaryTypeMap hS hG (g • η)) := by
  let Γ := minTypeRay hS hG η
  have hΓ := isCombGeodesicRay_minTypeRay hS hG η
  have hΓ_lim : cayleyRayLimit hS hG hΓ = η := cayleyRayLimit_minTypeRay hS hG η
  by_cases hstep : (boundaryTypeMap hS hG η 0 : G) = g⁻¹
  · left
    let γ : ℕ → G := fun n ↦ g * Γ (1 + n)
    have hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ :=
      (hΓ.shift 1).map_iso (SimpleGraph.mulCayleyLeftIso S g)
    have hγ0 : γ 0 = 1 := by
      change g * minTypeRay hS hG η (0 + 1) = 1
      rw [minTypeRay_succ, minTypeRay_zero, one_mul, hstep, mul_inv_cancel]
    have hγ_lim : cayleyRayLimit hS hG hγ = g • η := by
      calc cayleyRayLimit hS hG hγ
          = g • cayleyRayLimit hS hG (hΓ.shift 1) := (smul_cayleyRayLimit hS hG g _).symm
        _ = g • cayleyRayLimit hS hG hΓ := by rw [cayleyRayLimit_shift]
        _ = g • η := by rw [hΓ_lim]
    have hγ_mem : γ ∈ cayleyCGRSet hS hG (1 : G) (g • η) :=
      mem_cayleyCGRSet_iff.mpr ⟨hγ, hγ0, hγ_lim⟩
    have huniq := subsingleton_cayleyCGRSet_of_isTree hS hG hT (1 : G) (g • η)
      (minTypeRay_mem_cayleyCGRSet hS hG (g • η)) hγ_mem
    ext n
    rw [← rayType_minTypeRay hS hG (g • η), rayType_coe_apply, huniq]
    change (γ n)⁻¹ * γ (n + 1) = (boundaryTypeMap hS hG η (n + 1) : G)
    have hadd : 1 + (n + 1) = (1 + n) + 1 := by omega
    simp only [γ, Γ, hadd, minTypeRay_succ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [Nat.add_comm 1 n]
  · right
    let γ : ℕ → G := fun n ↦ if n = 0 then (1 : G) else g * Γ (n - 1)
    have hne1g : (1 : G) ≠ g := fun h ↦ h1 (h ▸ hg)
    have hadj0 : (SimpleGraph.mulCayley S).Adj (1 : G) g :=
      (mulCayley_adj_iff_mem hS.inv_eq_self).mpr ⟨hne1g, by simpa using hg⟩
    have hadj_γ : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1)) := by
      intro n
      cases n with
      | zero =>
        simp only [γ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        dsimp only [Γ]
        rwa [minTypeRay_zero, mul_one]
      | succ k =>
        simp only [γ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact SimpleGraph.mulCayley_adj_mul_iff_right.mpr (hΓ.adj_succ k)
    have hnb_γ : ∀ i : ℕ, γ i ≠ γ (i + 2) := fun i heq ↦ by
      cases i with
      | zero =>
        simp only [γ, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at heq
        dsimp only [Γ] at heq
        rw [show (2 - 1 : ℕ) = 0 + 1 by rfl, minTypeRay_succ, minTypeRay_zero, one_mul] at heq
        exact hstep (eq_inv_of_mul_eq_one_right heq.symm)
      | succ k =>
        simp only [γ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at heq
        have hΓ_eq : Γ k = Γ (k + 2) := mul_left_cancel heq
        have hd : (SimpleGraph.mulCayley S).dist (Γ k) (Γ (k + 2)) = 2 := by
          rw [hΓ.dist_of_le (by omega : k ≤ k + 2)]; omega
        rw [hΓ_eq, SimpleGraph.dist_self] at hd
        omega
    have hwalk : ∀ (len start : ℕ),
        ∃ p : (SimpleGraph.mulCayley S).Walk (γ start) (γ (start + len)),
          p.length = len ∧ ∀ j ≤ len, p.getVert j = γ (start + j) := by
      intro len
      induction len with
      | zero =>
        intro start
        exact ⟨Walk.nil, rfl, fun j hj ↦ by simp [Nat.le_zero.mp hj]⟩
      | succ len ih =>
        intro start
        obtain ⟨q, hq_len, hq_v⟩ := ih (start + 1)
        refine ⟨(Walk.cons (hadj_γ start) q).copy rfl (congrArg γ (by omega)), ?_, fun j hj ↦ ?_⟩
        · simpa using hq_len
        · cases j with
          | zero => simp
          | succ k =>
            simp only [Walk.getVert_copy, Walk.getVert_cons_succ]
            rw [hq_v k (by omega)]
            congr 1; omega
    have hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ := by
      rw [SimpleGraph.isCombGeodesicRay_iff]
      intro a b
      suffices hle : ∀ {u v : ℕ}, u ≤ v → (SimpleGraph.mulCayley S).dist (γ u) (γ v) = v - u by
        rcases le_total a b with hab | hba
        · rw [hle hab, Nat.dist_eq_sub_of_le hab]
        · rw [SimpleGraph.dist_comm, hle hba, Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
      intro u v huv
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
      obtain ⟨p, hlen, hpv⟩ := hwalk d u
      have hp_path : p.IsPath := by
        refine isPath_of_forall_getVert_ne_add_two hT p fun i hi ↦ ?_
        rw [hpv i (by omega), hpv (i + 2) (by omega), ← Nat.add_assoc]
        exact hnb_γ (u + i)
      have hp_geo := isGeodesic_of_isPath hT hp_path
      rw [← Walk.isGeodesic_iff.mp hp_geo, hlen, Nat.add_sub_cancel_left]
    have hγ_sh : (fun n ↦ γ (1 + n)) = fun n ↦ (SimpleGraph.mulCayleyLeftIso S g) (Γ n) := by
      funext n
      simp [γ, show 1 + n - 1 = n by omega]
    have hγ_lim : cayleyRayLimit hS hG hγ = g • η := by
      rw [← cayleyRayLimit_shift hS hG hγ 1]
      have heq_lim : cayleyRayLimit hS hG (hγ.shift 1) =
          cayleyRayLimit hS hG (hΓ.map_iso (SimpleGraph.mulCayleyLeftIso S g)) :=
        (cayleyRayLimit_eq_iff_bdd_dist hS hG _ _).mpr ⟨0, fun n ↦ by
          have := congr_fun hγ_sh n
          dsimp only [Γ] at this ⊢
          rw [this]
          simp⟩
      rw [heq_lim, ← smul_cayleyRayLimit hS hG g hΓ, hΓ_lim]
    have hγ_mem : γ ∈ cayleyCGRSet hS hG (1 : G) (g • η) :=
      mem_cayleyCGRSet_iff.mpr ⟨hγ, by simp [γ], hγ_lim⟩
    have huniq := subsingleton_cayleyCGRSet_of_isTree hS hG hT (1 : G) (g • η)
      (minTypeRay_mem_cayleyCGRSet hS hG (g • η)) hγ_mem
    ext n
    rw [PiNat.shift_apply, ← rayType_minTypeRay hS hG (g • η), rayType_coe_apply, huniq]
    simp only [γ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Γ, minTypeRay_succ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Exact preservation of extended graph distance under `boundaryTypeMap` when
`SimpleGraph.mulCayley S` is a tree with `1 ∉ S` (`main.tex` lines 524–525). -/
theorem pathEDist_schreierGraph_eq_of_isTree {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (hT : (SimpleGraph.mulCayley S).IsTree) (h1 : (1 : G) ∉ S) (η ζ : CayleyBoundary hS hG) :
    (schreierGraph S (CayleyBoundary hS hG)).pathEDist η ζ =
      (PiNat.shiftFunctionalGraph S).pathEDist
        (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ) := by
  refine le_antisymm (pathEDist_schreierGraph_le_shiftFunctionalGraph hS hG η ζ) ?_
  let hom : (schreierGraph S (CayleyBoundary hS hG)) →g PiNat.shiftFunctionalGraph S :=
    { toFun := boundaryTypeMap hS hG
      map_rel' := fun {u v} hadj ↦ by
        rw [schreierGraph_adj hS.inv_eq_self] at hadj
        obtain ⟨hne, g, hg, rfl⟩ := hadj
        refine ⟨fun h ↦ hne (injective_boundaryTypeMap hS hG h), ?_⟩
        rcases boundaryTypeMap_smul_eq_shift_or_of_isTree hS hG hT h1 u hg with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm }
  rw [SimpleGraph.pathEDist_apply, SimpleGraph.pathEDist_apply, ENat.toENNReal_le]
  exact hom.edist_le η ζ

/-- Exact orbit-tail reduction when `SimpleGraph.mulCayley S` is a tree with `1 ∉ S`
(`main.tex` lines 524–526). -/
theorem orbitRel_iff_shiftTailEquiv_of_isTree {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (hT : (SimpleGraph.mulCayley S).IsTree) (h1 : (1 : G) ∉ S) (η ζ : CayleyBoundary hS hG) :
    MulAction.orbitRel G (CayleyBoundary hS hG) η ζ ↔
      PiNat.ShiftTailEquiv (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ) := by
  rw [← reachableSetoid_schreierGraph_eq_orbitRel hS.inv_eq_self hS.closure_eq_top]
  change (schreierGraph S (CayleyBoundary hS hG)).Reachable η ζ ↔ _
  rw [← SimpleGraph.finiteDistRel_pathEDist_iff, Descriptive.finiteDistRel_iff,
    pathEDist_schreierGraph_eq_of_isTree hS hG hT h1 η ζ, ← Descriptive.finiteDistRel_iff,
    SimpleGraph.finiteDistRel_pathEDist_iff, PiNat.reachable_shiftFunctionalGraph_iff]

end TreeCayleyShift

section FreeGroupFin2

/-- The reduced symmetric generating set $S = \{a, b, a^{-1}, b^{-1}\}$ of `FreeGroup (Fin 2)`
(`main.tex` line 516). -/
def freeGroupFin2ReducedGenSet : Set (FreeGroup (Fin 2)) :=
  Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) ∪
    (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))⁻¹

lemma freeGroupFin2ReducedGenSet_def :
    freeGroupFin2ReducedGenSet =
      Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) ∪
        (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))⁻¹ := by rfl

@[simp]
lemma mem_freeGroupFin2ReducedGenSet_iff {s : FreeGroup (Fin 2)} :
    s ∈ freeGroupFin2ReducedGenSet ↔
      (∃ i : Fin 2, FreeGroup.of i = s) ∨ ∃ i : Fin 2, (FreeGroup.of i)⁻¹ = s := by
  rw [freeGroupFin2ReducedGenSet_def, Set.mem_union, Set.mem_range, Set.mem_inv, Set.mem_range]
  refine or_congr_right ⟨fun ⟨i, hi⟩ ↦ ⟨i, inv_eq_iff_eq_inv.mpr hi⟩, ?_⟩
  rintro ⟨i, hi⟩
  exact ⟨i, inv_eq_iff_eq_inv.mp hi⟩

lemma isFinSymmGen_freeGroupFin2ReducedGenSet :
    IsFinSymmGen freeGroupFin2ReducedGenSet := by
  rw [isFinSymmGen_iff]
  refine ⟨(Set.finite_range _).union (Set.finite_range _).inv, ?_, ?_⟩
  · simp [freeGroupFin2ReducedGenSet, Set.union_inv, Set.union_comm]
  · refine top_unique fun x _ ↦ ?_
    have hx : x ∈ Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) := by
      rw [FreeGroup.closure_range_of]
      exact Subgroup.mem_top x
    exact Subgroup.closure_mono Set.subset_union_left hx

lemma one_notMem_freeGroupFin2ReducedGenSet :
    (1 : FreeGroup (Fin 2)) ∉ freeGroupFin2ReducedGenSet := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · have := congrArg FreeGroup.toWord hi
    simp [FreeGroup.toWord_of] at this
  · have hi' : FreeGroup.of i = 1 := hi.trans inv_one
    have := congrArg FreeGroup.toWord hi'
    simp [FreeGroup.toWord_of] at this

lemma mulCayley_freeGroupFin2ReducedGenSet_eq :
    SimpleGraph.mulCayley freeGroupFin2ReducedGenSet =
      SimpleGraph.mulCayley (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) := by
  ext u v
  simp only [SimpleGraph.mulCayley_adj, freeGroupFin2ReducedGenSet, Set.mem_union, Set.mem_inv]
  constructor
  · rintro ⟨hne, (h | h) | (h | h)⟩
    · exact ⟨hne, Or.inl h⟩
    · refine ⟨hne, Or.inr ?_⟩
      simpa [mul_inv_rev] using h
    · exact ⟨hne, Or.inr h⟩
    · refine ⟨hne, Or.inl ?_⟩
      simpa [mul_inv_rev] using h
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩

/-- `SimpleGraph.mulCayley freeGroupFin2ReducedGenSet` is a tree. -/
theorem isTree_mulCayley_freeGroupFin2 :
    (SimpleGraph.mulCayley freeGroupFin2ReducedGenSet).IsTree := by
  rw [mulCayley_freeGroupFin2ReducedGenSet_eq]
  exact SimpleGraph.isTree_mulCayley_freeGroup_of (Fin 2)

/-- **Free-group boundary shift identity (`\label{eq:shift}`, `main.tex` lines 519–523)**:
for `FreeGroup (Fin 2)` with generating set `S = {a, b, a⁻¹, b⁻¹}` and any linear order on `S`,
every `g ∈ S` and `η : ∂𝔽₂` satisfy either $\sigma_{g\eta} = s(\sigma_\eta)$ or
$\sigma_\eta = s(\sigma_{g\eta})$. -/
theorem boundaryTypeMap_freeGroupFin2_smul_eq_shift_or
    (ord : LinearOrder freeGroupFin2ReducedGenSet)
    (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)))
    (η : CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG)
    {g : FreeGroup (Fin 2)} (hg : g ∈ freeGroupFin2ReducedGenSet) :
    let _ := ord
    boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG (g • η) =
        PiNat.shift (boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG η) ∨
      boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG η =
        PiNat.shift (boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG (g • η)) :=
  let _ := ord
  boundaryTypeMap_smul_eq_shift_or_of_isTree isFinSymmGen_freeGroupFin2ReducedGenSet hG
    isTree_mulCayley_freeGroupFin2 one_notMem_freeGroupFin2ReducedGenSet η hg

/-- Exact preservation of extended graph distance under `boundaryTypeMap` on `∂𝔽₂`
(`main.tex` lines 524–525). -/
theorem pathEDist_schreierGraph_freeGroupFin2_eq
    (ord : LinearOrder freeGroupFin2ReducedGenSet)
    (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)))
    (η ζ : CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG) :
    let _ := ord
    (schreierGraph freeGroupFin2ReducedGenSet
        (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG)).pathEDist η ζ =
      (PiNat.shiftFunctionalGraph freeGroupFin2ReducedGenSet).pathEDist
        (boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG η)
        (boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG ζ) :=
  let _ := ord
  pathEDist_schreierGraph_eq_of_isTree isFinSymmGen_freeGroupFin2ReducedGenSet hG
    isTree_mulCayley_freeGroupFin2 one_notMem_freeGroupFin2ReducedGenSet η ζ

/-- Exact orbit-tail reduction on `∂𝔽₂` (`main.tex` lines 524–526). -/
theorem orbitRel_freeGroupFin2_iff_shiftTailEquiv
    (ord : LinearOrder freeGroupFin2ReducedGenSet)
    (hG : TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)))
    (η ζ : CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG) :
    let _ := ord
    MulAction.orbitRel (FreeGroup (Fin 2))
        (CayleyBoundary isFinSymmGen_freeGroupFin2ReducedGenSet hG) η ζ ↔
      PiNat.ShiftTailEquiv
        (boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG η)
        (boundaryTypeMap isFinSymmGen_freeGroupFin2ReducedGenSet hG ζ) :=
  let _ := ord
  orbitRel_iff_shiftTailEquiv_of_isTree isFinSymmGen_freeGroupFin2ReducedGenSet hG
    isTree_mulCayley_freeGroupFin2 one_notMem_freeGroupFin2ReducedGenSet η ζ

end FreeGroupFin2

end Papers.arxiv_2306_02056
