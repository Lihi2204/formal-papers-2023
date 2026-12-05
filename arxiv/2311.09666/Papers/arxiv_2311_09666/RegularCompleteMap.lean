module

public import PaperLib.Combinatorics.RibbonGraph.CayleyMap
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SimpleEmbedding
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.QuotientGroup.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gyurki, Sona Pavlikova, Jozef Siran,
   "Orientably-regular embeddings of complete multigraphs", arXiv:2311.09666,
   https://arxiv.org/abs/2311.09666, DOI: https://doi.org/10.1016/j.jctb.2024.11.004. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Orientably-Regular Embeddings of Complete Multigraphs (Sections 2–3)

This module formalizes the foundational theory of orientably-regular maps and embeddings of
complete multigraphs $K_r^{(t)}$ from Sections 2 and 3 of Gyürki–Pavlíková–Širáň
(`arXiv:2311.09666`), stated directly on `TauCeti.RibbonGraph`:

1. **Right commutator (`rcomm`)**: `[a, b] = a⁻¹ * b⁻¹ * a * b`.
2. **Complete multigraph maps and invariants**: `IsCompleteMultigraph`,
   `IsOrientablyRegularCompleteMultigraph`, `SchlafliType`, `IsSelfDual`, rotational powers
   `rotPower`, vertex actions `autVertexAct`, Cayley and balanced Cayley maps (`IsCayleyMap`,
   `IsBalancedCayleyMap`), isomorphism invariance, and `CompleteMultigraphMapClass`.
3. **Cayley-map characterization (Section 2)**: `isoCayleyMap`, `cayleyMap_iso_iff`,
   `isSelfDual_iff_exists_mulAut_swap`, `schlafliType_of_isRegular`, exact dart/edge/automorphism
   and generator-order formulas, and complement characterizations of Cayley maps.
4. **Quotients, centrality, and converse lift criteria (Section 3)**: `N = ⟨y^{r-1}⟩` equals the
   vertex-action kernel (normal of order `t`), `z ∉ N`, the quotient map embeds `K_r`, `N` is
   central for `r ≥ 3`, and both direct-coset and quotient lift criteria recover `K_r^{(t)}`.
5. **Wilson operator (`rotPower`)**: `rotPower_iso_cayleyMap`, preservation of orientably-regular
   `K_r^{(t)}` embeddings, composition/periodicity, and `wilsonOrbitRel` / `wilsonOrbitSetoid`.
-/

public section

namespace Papers.arxiv_2311_09666

universe u

open PaperLib TauCeti
open scoped PaperLib.RibbonGraph

/-! ### 1. Right Commutator -/

section RightCommutator

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Right commutator `[a, b] = a⁻¹ * b⁻¹ * a * b`, matching the convention of arXiv:2311.09666. -/
@[expose] def rcomm (a b : G) : G := a⁻¹ * b⁻¹ * a * b

/-- Definitional unfolding of `rcomm`. -/
theorem rcomm_def (a b : G) : rcomm a b = a⁻¹ * b⁻¹ * a * b := rfl

/-- `rcomm 1 b = 1`. -/
@[simp] theorem rcomm_one_left (b : G) : rcomm (1 : G) b = 1 := by simp [rcomm]

/-- `rcomm a 1 = 1`. -/
@[simp] theorem rcomm_one_right (a : G) : rcomm a (1 : G) = 1 := by simp [rcomm]

/-- `rcomm a a = 1`. -/
@[simp] theorem rcomm_self (a : G) : rcomm a a = 1 := by simp [rcomm]

/-- `rcomm a b = 1` if and only if `a` and `b` commute. -/
@[simp] theorem rcomm_eq_one_iff_commute (a b : G) : rcomm a b = 1 ↔ Commute a b := by
  rw [rcomm_def, Commute, SemiconjBy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc a * b = b * a * (a⁻¹ * b⁻¹ * a * b) := by group
      _ = b * a := by rw [h, mul_one]
  · calc a⁻¹ * b⁻¹ * a * b = a⁻¹ * b⁻¹ * (a * b) := by group
      _ = a⁻¹ * b⁻¹ * (b * a) := by rw [h]
      _ = 1 := by group

/-- The inverse of `rcomm a b` is `rcomm b a`. -/
theorem rcomm_inv (a b : G) : (rcomm a b)⁻¹ = rcomm b a := by simp only [rcomm_def]; group

/-- Right-inverse identity `rcomm a b⁻¹ = b * (rcomm a b)⁻¹ * b⁻¹`. -/
theorem rcomm_inv_right (a b : G) : rcomm a b⁻¹ = b * (rcomm a b)⁻¹ * b⁻¹ := by
  simp only [rcomm_def]; group

/-- Relation to Mathlib's commutator element: `rcomm a b = ⁅a⁻¹, b⁻¹⁆`. -/
theorem rcomm_eq_commutatorElement_inv (a b : G) : rcomm a b = ⁅a⁻¹, b⁻¹⁆ := by
  simp only [rcomm_def, commutatorElement_def, inv_inv]

/-- For involutions `a ^ 2 = 1` and `b ^ 2 = 1`, `rcomm a b = ⁅a, b⁆`. -/
theorem rcomm_eq_commutatorElement_of_sq_eq_one {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    rcomm a b = ⁅a, b⁆ := by
  have ha' : a⁻¹ = a := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
  have hb' : b⁻¹ = b := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
  rw [rcomm_eq_commutatorElement_inv, ha', hb']

/-- Group homomorphisms preserve `rcomm`. -/
@[simp] theorem map_rcomm {H : Type*} [Group H] (f : G →* H) (a b : G) :
    f (rcomm a b) = rcomm (f a) (f b) := by
  simp only [rcomm_def, map_mul, map_inv]

end RightCommutator

/-! ### 2. Complete Multigraph Maps, Invariants, and Isomorphism Classes -/

section MapPredicates

variable (M : RibbonGraph.{u})

/-- `M` embeds the complete multigraph `K_r^{(t)}`: `r` vertices, no loops, and `t` darts between
every ordered pair of distinct vertices. -/
@[expose] def IsCompleteMultigraph (r t : ℕ) : Prop :=
  M.vertexCount = r ∧ (∀ d : M.D, M.vertexOf d ≠ M.vertexOf (M.edgeRev d)) ∧
    ∀ u v : M.Vertex, u ≠ v →
      (Finset.univ.filter fun d : M.D ↦
        M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v).card = t

/-- A complete multigraph embedding of multiplicity `1` is a simple ribbon graph. -/
theorem IsCompleteMultigraph.isSimple {M : RibbonGraph.{u}} {r : ℕ}
    (hM : IsCompleteMultigraph M r 1) : M.IsSimple := by
  rw [M.isSimple_iff]
  refine ⟨hM.2.1, fun d₁ d₂ hsrc htgt ↦ ?_⟩
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hM.2.2 _ _ (hM.2.1 d₁))
  have h1 : d₁ ∈ ({d} : Finset M.D) := hd ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
  have h2 : d₂ ∈ ({d} : Finset M.D) :=
    hd ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc.symm, htgt.symm⟩
  exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm

/-- An orientably-regular embedding of `K_r^{(t)}`. -/
@[expose] def IsOrientablyRegularCompleteMultigraph (r t : ℕ) : Prop :=
  M.IsRegular ∧ IsCompleteMultigraph M r t

/-- A ribbon graph has Schläfli type `{m, n}` when every face has degree `m` and every vertex has
valency `n`. -/
@[expose] def SchlafliType (m n : ℕ) : Prop :=
  (∀ f : M.Face, M.faceDegree f = m) ∧ (∀ v : M.Vertex, M.vertexDegree v = n)

/-- A ribbon graph is self-dual when isomorphic to its Poincaré dual `M.dual`. -/
@[expose] def IsSelfDual : Prop := Nonempty (M.Iso M.dual)

/-- The `j`-th rotational power (Wilson operator) of `M`, replacing `rot` with `rot ^ j`. -/
@[expose] def rotPower (j : ℕ) : RibbonGraph.{u} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  rot := M.rot ^ j
  edgeRev := M.edgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- The vertex rotation of `rotPower M j` is `M.rot ^ j`. -/
@[simp] theorem rot_rotPower (j : ℕ) : (rotPower M j).rot = M.rot ^ j := rfl

/-- The edge reversal of `rotPower M j` is `M.edgeRev`. -/
@[simp] theorem edgeRev_rotPower (j : ℕ) : (rotPower M j).edgeRev = M.edgeRev := rfl

/-- The `1`-st rotational power is `M`. -/
@[simp] theorem rotPower_one : rotPower M 1 = M := by cases M; simp [rotPower]

/-- Composing rotational powers multiplies exponents. -/
theorem rotPower_mul (j₁ j₂ : ℕ) : rotPower (rotPower M j₁) j₂ = rotPower M (j₁ * j₂) := by
  cases M; dsimp only [rotPower]; congr 1; exact (pow_mul _ _ _).symm

/-- `rotPower M j` depends on `j` only modulo `orderOf M.rot`. -/
theorem rotPower_mod_orderOf (j : ℕ) : rotPower M (j % orderOf M.rot) = rotPower M j := by
  cases M; simp [rotPower, pow_mod_orderOf]

/-- Left action of `M.Aut` on `M.Vertex`. -/
@[expose] def autVertexAct (f : M.Aut) (v : M.Vertex) : M.Vertex := f.vertexEquiv v

/-- The vertex action of `M.Aut` as a homomorphism `M.Aut →* Equiv.Perm M.Vertex`. -/
@[expose] def autVertexActHom : M.Aut →* Equiv.Perm M.Vertex where
  toFun f := f.vertexEquiv
  map_one' := RibbonGraph.Iso.vertexEquiv_refl M
  map_mul' f g := RibbonGraph.Iso.vertexEquiv_trans g f

/-- `autVertexActHom M f v = autVertexAct M f v`. -/
@[simp] theorem autVertexActHom_apply (f : M.Aut) (v : M.Vertex) :
    autVertexActHom M f v = autVertexAct M f v := rfl

/-- The identity automorphism acts trivially on vertices. -/
@[simp] theorem autVertexAct_one (v : M.Vertex) : autVertexAct M 1 v = v := by
  rw [← autVertexActHom_apply, map_one, Equiv.Perm.one_apply]

/-- `autVertexAct` is a left action of `M.Aut` on `M.Vertex`. -/
theorem autVertexAct_mul (f g : M.Aut) (v : M.Vertex) :
    autVertexAct M (f * g) v = autVertexAct M f (autVertexAct M g v) := by
  rw [← autVertexActHom_apply, map_mul, Equiv.Perm.mul_apply]; rfl

/-- `autVertexAct M f` sends `M.vertexOf d` to `M.vertexOf (f.dart d)`. -/
@[simp] theorem autVertexAct_vertexOf (f : M.Aut) (d : M.D) :
    autVertexAct M f (M.vertexOf d) = M.vertexOf (f.dart d) :=
  f.vertexEquiv_vertexOf d

/-- A subgroup `K ≤ M.Aut` acts regularly on `M.Vertex`. -/
@[expose] def IsRegularVertexSubgroup (K : Subgroup M.Aut) : Prop :=
  Nonempty M.Vertex ∧ ∀ u v : M.Vertex, ∃! k : K, autVertexAct M k.1 u = v

/-- `M` is a Cayley map when some subgroup `K ≤ M.Aut` acts regularly on `M.Vertex`. -/
@[expose] def IsCayleyMap : Prop := ∃ K : Subgroup M.Aut, IsRegularVertexSubgroup M K

/-- `M` is a balanced Cayley map when some normal subgroup `K ◁ M.Aut` acts regularly on
`M.Vertex`. -/
@[expose] def IsBalancedCayleyMap : Prop :=
  ∃ K : Subgroup M.Aut, K.Normal ∧ IsRegularVertexSubgroup M K

end MapPredicates

section IsoInvariance

variable {M N : RibbonGraph.{u}}

/-- Functorial action of Poincaré duality on ribbon-graph isomorphisms. -/
def isoDual (f : M.Iso N) : M.dual.Iso N.dual where
  dart := f.dart
  map_rot := f.map_facePerm
  map_edgeRev := f.map_edgeRev

/-- Functorial action of `rotPower` on ribbon-graph isomorphisms. -/
def isoRotPower (f : M.Iso N) (j : ℕ) : (rotPower M j).Iso (rotPower N j) where
  dart := f.dart
  map_rot d := by
    let d' : M.D := d
    change f.dart ((M.rot ^ j) d') = (N.rot ^ j) (f.dart d')
    have hconj : f.dart.permCongr (M.rot ^ j) = N.rot ^ j := by
      simpa [f.permCongr_rot] using map_pow f.dart.permCongrHom M.rot j
    rw [← hconj, Equiv.permCongr_apply, f.dart.symm_apply_apply]
  map_edgeRev := f.map_edgeRev

/-- Group isomorphism `M.Aut ≃* N.Aut` induced by conjugation along `f : M.Iso N`. -/
def isoAutMulEquiv (f : M.Iso N) : M.Aut ≃* N.Aut where
  toFun g := (f.symm.trans g).trans f
  invFun h := (f.trans h).trans f.symm
  left_inv g := RibbonGraph.Iso.ext <| Equiv.ext fun d ↦ by simp
  right_inv h := RibbonGraph.Iso.ext <| Equiv.ext fun d ↦ by simp
  map_mul' g₁ g₂ := RibbonGraph.Iso.ext <| Equiv.ext fun d ↦ by
    simp [RibbonGraph.Aut.mul_dart]

private theorem autVertexAct_isoAutMulEquiv (f : M.Iso N) (g : M.Aut) (v : M.Vertex) :
    autVertexAct N (isoAutMulEquiv f g) (f.vertexEquiv v) = f.vertexEquiv (autVertexAct M g v) := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  simp [isoAutMulEquiv]

private theorem card_dart_filter_of_iso (f : M.Iso N) (u v : M.Vertex) :
    (Finset.univ.filter fun d : M.D ↦
      M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v).card =
    (Finset.univ.filter fun d : N.D ↦
      N.vertexOf d = f.vertexEquiv u ∧ N.vertexOf (N.edgeRev d) = f.vertexEquiv v).card := by
  refine Finset.card_bij (fun d _ ↦ f.dart d) ?_ (fun _ _ _ _ h ↦ f.dart.injective h) ?_
  · intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨Finset.mem_univ _, by rw [← f.vertexEquiv_vertexOf, hd.2.1],
      by rw [← f.map_edgeRev, ← f.vertexEquiv_vertexOf, hd.2.2]⟩
  · intro d hd
    rw [Finset.mem_filter] at hd
    refine ⟨f.dart.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      f.dart.apply_symm_apply d⟩
    · apply f.vertexEquiv.injective
      rw [f.vertexEquiv_vertexOf, f.dart.apply_symm_apply, hd.2.1]
    · apply f.vertexEquiv.injective
      rw [f.vertexEquiv_vertexOf, f.map_edgeRev, f.dart.apply_symm_apply, hd.2.2]

private theorem isCompleteMultigraph_of_iso (f : M.Iso N) {r t : ℕ}
    (hM : IsCompleteMultigraph M r t) : IsCompleteMultigraph N r t := by
  refine ⟨f.vertexCount_eq.symm.trans hM.1, fun d hd ↦ hM.2.1 (f.dart.symm d) ?_, fun u v huv ↦ ?_⟩
  · apply f.vertexEquiv.injective
    rw [f.vertexEquiv_vertexOf, f.vertexEquiv_vertexOf, f.map_edgeRev, f.dart.apply_symm_apply]
    exact hd
  · have h := card_dart_filter_of_iso f (f.vertexEquiv.symm u) (f.vertexEquiv.symm v)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm.trans (hM.2.2 _ _ (f.vertexEquiv.symm.injective.ne huv))

/-- `IsCompleteMultigraph` is invariant under ribbon-graph isomorphism. -/
theorem isCompleteMultigraph_iff_of_iso (f : M.Iso N) (r t : ℕ) :
    IsCompleteMultigraph M r t ↔ IsCompleteMultigraph N r t :=
  ⟨isCompleteMultigraph_of_iso f, isCompleteMultigraph_of_iso f.symm⟩

/-- `IsOrientablyRegularCompleteMultigraph` is invariant under ribbon-graph isomorphism. -/
theorem isOrientablyRegularCompleteMultigraph_iff_of_iso (f : M.Iso N) (r t : ℕ) :
    IsOrientablyRegularCompleteMultigraph M r t ↔ IsOrientablyRegularCompleteMultigraph N r t :=
  and_congr f.isRegular_iff (isCompleteMultigraph_iff_of_iso f r t)

/-- `SchlafliType` is invariant under ribbon-graph isomorphism. -/
theorem schlafliType_iff_of_iso (f : M.Iso N) (m n : ℕ) :
    SchlafliType M m n ↔ SchlafliType N m n := by
  have hf := f.isRegularFaceMap_iff m
  rw [M.isRegularFaceMap_iff, N.isRegularFaceMap_iff] at hf
  refine and_congr hf ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · rw [← f.vertexEquiv.apply_symm_apply v, f.vertexDegree_eq]; exact h _
  · rw [← f.vertexDegree_eq]; exact h _

/-- `IsSelfDual` is invariant under ribbon-graph isomorphism. -/
theorem isSelfDual_iff_of_iso (f : M.Iso N) : IsSelfDual M ↔ IsSelfDual N :=
  ⟨fun ⟨g⟩ ↦ ⟨(f.symm.trans g).trans (isoDual f)⟩,
   fun ⟨g⟩ ↦ ⟨(f.trans g).trans (isoDual f.symm)⟩⟩

private theorem isRegularVertexSubgroup_map (f : M.Iso N) {K : Subgroup M.Aut}
    (hK : IsRegularVertexSubgroup M K) :
    IsRegularVertexSubgroup N (K.map (isoAutMulEquiv f).toMonoidHom) := by
  refine ⟨⟨f.vertexEquiv hK.1.some⟩, fun u v ↦ ?_⟩
  obtain ⟨k, hk, huniq⟩ := hK.2 (f.vertexEquiv.symm u) (f.vertexEquiv.symm v)
  refine ⟨⟨isoAutMulEquiv f k.1, k.1, k.2, rfl⟩,
    by simpa [hk] using autVertexAct_isoAutMulEquiv f k.1 (f.vertexEquiv.symm u), ?_⟩
  rintro ⟨_, g, hg, rfl⟩ hguv
  apply Subtype.ext; change isoAutMulEquiv f g = isoAutMulEquiv f k.1; congr 1
  have hgv : autVertexAct M g (f.vertexEquiv.symm u) = f.vertexEquiv.symm v := by
    apply f.vertexEquiv.injective
    rw [← autVertexAct_isoAutMulEquiv f g, f.vertexEquiv.apply_symm_apply,
      f.vertexEquiv.apply_symm_apply]
    exact hguv
  exact congrArg Subtype.val (huniq ⟨g, hg⟩ hgv)

/-- `IsCayleyMap` is invariant under ribbon-graph isomorphism. -/
theorem isCayleyMap_iff_of_iso (f : M.Iso N) : IsCayleyMap M ↔ IsCayleyMap N :=
  ⟨fun ⟨_, hK⟩ ↦ ⟨_, isRegularVertexSubgroup_map f hK⟩,
   fun ⟨_, hK⟩ ↦ ⟨_, isRegularVertexSubgroup_map f.symm hK⟩⟩

/-- `IsBalancedCayleyMap` is invariant under ribbon-graph isomorphism. -/
theorem isBalancedCayleyMap_iff_of_iso (f : M.Iso N) :
    IsBalancedCayleyMap M ↔ IsBalancedCayleyMap N :=
  ⟨fun ⟨_, hN, hK⟩ ↦ ⟨_, hN.map (isoAutMulEquiv f).toMonoidHom (isoAutMulEquiv f).surjective,
      isRegularVertexSubgroup_map f hK⟩,
   fun ⟨_, hN, hK⟩ ↦
      ⟨_, hN.map (isoAutMulEquiv f.symm).toMonoidHom (isoAutMulEquiv f.symm).surjective,
        isRegularVertexSubgroup_map f.symm hK⟩⟩

end IsoInvariance

/-- Isomorphism setoid on orientably-regular embeddings of `K_r^{(t)}`. -/
@[expose] def CompleteMapSetoid (r t : ℕ) :
    Setoid { M : RibbonGraph.{0} // IsOrientablyRegularCompleteMultigraph M r t } where
  r M N := Nonempty (M.1.Iso N.1)
  iseqv := ⟨fun M ↦ ⟨RibbonGraph.Iso.refl M.1⟩, fun ⟨f⟩ ↦ ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

/-- Isomorphism classes of orientably-regular embeddings of `K_r^{(t)}`. -/
abbrev CompleteMultigraphMapClass (r t : ℕ) : Type 1 := Quotient (CompleteMapSetoid r t)

/-- Representatives yield the same class in `CompleteMultigraphMapClass r t` iff isomorphic. -/
@[simp] theorem completeMultigraphMapClass_eq_iff {r t : ℕ}
    (M N : { M : RibbonGraph.{0} // IsOrientablyRegularCompleteMultigraph M r t }) :
    Quotient.mk (CompleteMapSetoid r t) M = Quotient.mk (CompleteMapSetoid r t) N ↔
      Nonempty (M.1.Iso N.1) :=
  @Quotient.eq _ (CompleteMapSetoid r t) M N

/-! ### 3. Cayley-Map Characterization of Regular Maps (Section 2) -/

section CayleyCharacterization

private theorem mulRight_pow {G : Type*} [Group G] (g : G) (n : ℕ) :
    (Equiv.mulRight g : Equiv.Perm G) ^ n = Equiv.mulRight (g ^ n) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ]
    change (x * g ^ n) * g = x * (g ^ n * g); rw [mul_assoc]

private theorem mulRight_zpow {G : Type*} [Group G] (g : G) (n : ℤ) :
    (Equiv.mulRight g : Equiv.Perm G) ^ n = Equiv.mulRight (g ^ n) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact mulRight_pow g k
  | negSucc k =>
    ext x; rw [zpow_negSucc, mulRight_pow, zpow_negSucc]
    change (Equiv.mulRight (g ^ (k + 1)))⁻¹ x = x * (g ^ (k + 1))⁻¹; rfl

private theorem sameCycle_mulRight_iff {G : Type*} [Group G] (g a b : G) :
    (Equiv.mulRight g : Equiv.Perm G).SameCycle a b ↔ a⁻¹ * b ∈ Subgroup.zpowers g := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [mulRight_zpow] at hk; change a * g ^ k = b at hk; rw [← hk, inv_mul_cancel_left]
  · rw [mulRight_zpow]; change a * g ^ k = b; rw [hk, mul_inv_cancel_left]

private theorem vertexOf_cayleyMap_eq_iff {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {y z : G} {hz_ne : z ≠ 1} {hz_sq : z ^ 2 = 1} (a b : G) :
    (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf a =
      (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf b ↔ a⁻¹ * b ∈ Subgroup.zpowers y :=
  Quotient.eq.trans (sameCycle_mulRight_iff y a b)

private theorem minimalPeriod_mulRight {G : Type*} [Group G] (g a : G) :
    Function.minimalPeriod (Equiv.mulRight g) a = orderOf g := by
  have hper : ∀ k : ℕ, Function.IsPeriodicPt (Equiv.mulRight g) k a ↔ g ^ k = 1 := fun k ↦ by
    have hiter : (Equiv.mulRight g)^[k] a = a * g ^ k := by
      rw [← Equiv.Perm.coe_pow, mulRight_pow]; rfl
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    exact ⟨fun h ↦ mul_left_cancel (h.trans (mul_one a).symm), fun h ↦ by rw [h, mul_one]⟩
  exact Nat.dvd_antisymm
    (Function.IsPeriodicPt.minimalPeriod_dvd ((hper _).mpr (pow_orderOf_eq_one g)))
    (orderOf_dvd_of_pow_eq_one ((hper _).mp (Function.isPeriodicPt_minimalPeriod _ _)))

/-- Explicit isomorphism between a regular map `M` (with base dart `d₀`) and the Cayley map on
`M.Aut` generated by `M.vertexGen hM d₀` and `M.edgeInv hM d₀`. -/
noncomputable def isoCayleyMap {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D)
    [DecidableEq M.Aut] :
    M.Iso (RibbonGraph.cayleyMap (M.vertexGen hM d₀) (M.edgeInv hM d₀)
      (M.edgeInv_ne_one hM d₀) (M.edgeInv_sq hM d₀)) where
  dart := (M.autEvalEquiv hM d₀).symm
  map_rot d := by
    change (M.autEvalEquiv hM d₀).symm (M.rot d) =
      (M.autEvalEquiv hM d₀).symm d * M.vertexGen hM d₀
    apply (M.autEvalEquiv hM d₀).injective
    rw [Equiv.apply_symm_apply, RibbonGraph.autEvalEquiv_apply, RibbonGraph.Aut.mul_dart,
      Equiv.Perm.mul_apply, RibbonGraph.vertexGen_dart_apply,
      ((M.autEvalEquiv hM d₀).symm d).map_rot, RibbonGraph.autEvalEquiv_symm_dart_apply]
  map_edgeRev d := by
    change (M.autEvalEquiv hM d₀).symm (M.edgeRev d) =
      (M.autEvalEquiv hM d₀).symm d * M.edgeInv hM d₀
    apply (M.autEvalEquiv hM d₀).injective
    rw [Equiv.apply_symm_apply, RibbonGraph.autEvalEquiv_apply, RibbonGraph.Aut.mul_dart,
      Equiv.Perm.mul_apply, RibbonGraph.edgeInv_dart_apply,
      ((M.autEvalEquiv hM d₀).symm d).map_edgeRev, RibbonGraph.autEvalEquiv_symm_dart_apply]

/-- Every regular ribbon graph is isomorphic to its canonical Cayley map on `M.Aut`. -/
theorem iso_cayleyMap {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D) [DecidableEq M.Aut] :
    Nonempty (M.Iso (RibbonGraph.cayleyMap (M.vertexGen hM d₀) (M.edgeInv hM d₀)
      (M.edgeInv_ne_one hM d₀) (M.edgeInv_sq hM d₀))) :=
  ⟨isoCayleyMap hM d₀⟩

/-- Two Cayley regular maps on finite groups `G₁, G₂` are isomorphic iff there is a group
isomorphism `G₁ ≃* G₂` carrying `(y₁, z₁)` to `(y₂, z₂)`. -/
theorem cayleyMap_iso_iff {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [DecidableEq G₁]
    [Group G₂] [Fintype G₂] [DecidableEq G₂]
    {y₁ z₁ : G₁} (hz₁_ne : z₁ ≠ 1) (hz₁_sq : z₁ ^ 2 = 1) (hgen₁ : Subgroup.closure {y₁, z₁} = ⊤)
    {y₂ z₂ : G₂} (hz₂_ne : z₂ ≠ 1) (hz₂_sq : z₂ ^ 2 = 1) :
    Nonempty ((RibbonGraph.cayleyMap y₁ z₁ hz₁_ne hz₁_sq).Iso
        (RibbonGraph.cayleyMap y₂ z₂ hz₂_ne hz₂_sq)) ↔
      ∃ φ : G₁ ≃* G₂, φ y₁ = y₂ ∧ φ z₁ = z₂ := by
  constructor
  · rintro ⟨f⟩
    let fd : G₁ ≃ G₂ := f.dart
    let g₀ : G₂ := fd 1
    let e : G₁ ≃ G₂ := fd.trans (Equiv.mulLeft g₀⁻¹)
    have he1 : e 1 = 1 := inv_mul_cancel g₀
    have hey : ∀ a : G₁, e (a * y₁) = e a * y₂ := fun a ↦ by
      change g₀⁻¹ * fd (a * y₁) = g₀⁻¹ * fd a * y₂
      rw [mul_assoc]; exact congrArg (g₀⁻¹ * ·) (f.map_rot a)
    have hez : ∀ a : G₁, e (a * z₁) = e a * z₂ := fun a ↦ by
      change g₀⁻¹ * fd (a * z₁) = g₀⁻¹ * fd a * z₂
      rw [mul_assoc]; exact congrArg (g₀⁻¹ * ·) (f.map_edgeRev a)
    have hmul : ∀ b ∈ Subgroup.closure ({y₁, z₁} : Set G₁), ∀ a : G₁, e (a * b) = e a * e b := by
      intro b hb
      refine Subgroup.closure_induction (fun x hx a ↦ ?_) (fun a ↦ by rw [mul_one, he1, mul_one])
        (fun x y _ _ hx hy a ↦ ?_) (fun x _ hx a ↦ ?_) hb
      · rcases hx with hx | hx
        · rw [hx, hey a, ← one_mul y₁, hey 1, he1, one_mul]
        · rw [hx, hez a, ← one_mul z₁, hez 1, he1, one_mul]
      · have hxy : e (x * y) = e x * e y := by simpa [one_mul, he1] using hy x
        rw [← mul_assoc, hy, hx, hxy, mul_assoc]
      · have h1 : e (a * x⁻¹) * e x = e a := by rw [← hx, mul_assoc, inv_mul_cancel, mul_one]
        have h2 : e x⁻¹ = (e x)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by simpa [inv_mul_cancel, he1] using (hx x⁻¹).symm)
        rw [h2]; exact eq_mul_inv_of_mul_eq h1
    refine ⟨{ e with map_mul' := fun a b ↦ hmul b (hgen₁ ▸ Subgroup.mem_top b) a }, ?_, ?_⟩
    · simpa [one_mul, he1] using hey 1
    · simpa [one_mul, he1] using hez 1
  · rintro ⟨φ, hy, hz⟩
    exact ⟨{ dart := φ.toEquiv
             map_rot := fun (a : G₁) ↦ by change φ (a * y₁) = φ a * y₂; rw [map_mul, hy]
             map_edgeRev := fun (a : G₁) ↦ by change φ (a * z₁) = φ a * z₂; rw [map_mul, hz] }⟩

/-- Face-vertex generator version of `cayleyMap_iso_iff`. -/
theorem cayleyMap_iso_iff_face_vertex {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [DecidableEq G₁]
    [Group G₂] [Fintype G₂] [DecidableEq G₂]
    {y₁ z₁ : G₁} (hz₁_ne : z₁ ≠ 1) (hz₁_sq : z₁ ^ 2 = 1) (hgen₁ : Subgroup.closure {y₁, z₁} = ⊤)
    {y₂ z₂ : G₂} (hz₂_ne : z₂ ≠ 1) (hz₂_sq : z₂ ^ 2 = 1) :
    Nonempty ((RibbonGraph.cayleyMap y₁ z₁ hz₁_ne hz₁_sq).Iso
        (RibbonGraph.cayleyMap y₂ z₂ hz₂_ne hz₂_sq)) ↔
      ∃ φ : G₁ ≃* G₂, φ (z₁ * y₁⁻¹) = z₂ * y₂⁻¹ ∧ φ y₁ = y₂ := by
  rw [cayleyMap_iso_iff hz₁_ne hz₁_sq hgen₁ hz₂_ne hz₂_sq]
  refine exists_congr fun φ ↦ ⟨fun ⟨hy, hz⟩ ↦ ⟨by rw [map_mul, map_inv, hz, hy], hy⟩,
    fun ⟨hx, hy⟩ ↦ ⟨hy, ?_⟩⟩
  have h1 : φ z₁ * (φ y₁)⁻¹ = z₂ * y₂⁻¹ := by simpa [map_mul, map_inv] using hx
  rw [hy] at h1; exact mul_right_cancel h1

/-- **Self-duality criterion**: a regular map `M` is self-dual iff `M.Aut` admits an automorphism
interchanging `M.faceGen hM d₀` and `M.vertexGen hM d₀`. -/
theorem isSelfDual_iff_exists_mulAut_swap {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D) :
    IsSelfDual M ↔
      ∃ φ : MulAut M.Aut,
        φ (M.faceGen hM d₀) = M.vertexGen hM d₀ ∧ φ (M.vertexGen hM d₀) = M.faceGen hM d₀ := by
  classical
  set x := M.faceGen hM d₀; set y := M.vertexGen hM d₀; set z := M.edgeInv hM d₀
  have hxy : z = x * y := M.edgeInv_eq_faceGen_mul_vertexGen hM d₀
  have hz_ne : z ≠ 1 := M.edgeInv_ne_one hM d₀
  have hz_sq : z ^ 2 = 1 := M.edgeInv_sq hM d₀
  have hCD : (RibbonGraph.cayleyMap y z hz_ne hz_sq).dual.Iso
      (RibbonGraph.cayleyMap x z hz_ne hz_sq) :=
    { dart := Equiv.refl M.Aut
      map_rot := fun g ↦
        (DFunLike.congr_fun (RibbonGraph.facePerm_cayleyMap y z hz_ne hz_sq) g).trans <| by
          let g' : M.Aut := g
          change g' * (z * y⁻¹) = g' * x
          rw [hxy, mul_inv_cancel_right]
      map_edgeRev := fun _ ↦ rfl }
  have hsd : IsSelfDual M ↔ Nonempty ((RibbonGraph.cayleyMap y z hz_ne hz_sq).Iso
      (RibbonGraph.cayleyMap x z hz_ne hz_sq)) := by
    rw [isSelfDual_iff_of_iso (isoCayleyMap hM d₀)]
    exact ⟨fun ⟨g⟩ ↦ ⟨g.trans hCD⟩, fun ⟨g⟩ ↦ ⟨g.trans hCD.symm⟩⟩
  have hgen : Subgroup.closure ({y, z} : Set M.Aut) = ⊤ :=
    M.closure_vertexGen_edgeInv_eq_top hM d₀
  rw [hsd, cayleyMap_iso_iff hz_ne hz_sq hgen hz_ne hz_sq]
  refine ⟨fun ⟨ψ, hψy, hψz⟩ ↦ ⟨ψ.trans (MulAut.conj x⁻¹), ?_, ?_⟩,
    fun ⟨φ, hφx, hφy⟩ ↦ ⟨φ.trans (MulAut.conj x), ?_, ?_⟩⟩
  · have hψx : ψ x = x * y * x⁻¹ := by
      have hx : x = z * y⁻¹ := by rw [hxy, mul_inv_cancel_right]
      conv_lhs => rw [hx]
      rw [map_mul, map_inv, hψz, hψy, hxy]
    change x⁻¹ * ψ x * (x⁻¹)⁻¹ = y
    rw [hψx]; group
  · change x⁻¹ * ψ y * (x⁻¹)⁻¹ = x
    rw [hψy]; group
  · change x * φ y * x⁻¹ = x
    rw [hφy]; group
  · change x * φ z * x⁻¹ = z
    rw [hxy, map_mul, hφx, hφy]; group

/-- Every regular map `M` has Schläfli type `{orderOf (faceGen), orderOf (vertexGen)}`. -/
theorem schlafliType_of_isRegular {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D) :
    SchlafliType M (orderOf (M.faceGen hM d₀)) (orderOf (M.vertexGen hM d₀)) := by
  classical
  rw [schlafliType_iff_of_iso (isoCayleyMap hM d₀)]
  have hzy : M.edgeInv hM d₀ * (M.vertexGen hM d₀)⁻¹ = M.faceGen hM d₀ := by
    rw [M.edgeInv_eq_faceGen_mul_vertexGen hM d₀, mul_inv_cancel_right]
  refine ⟨fun f ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := (RibbonGraph.cayleyMap (M.vertexGen hM d₀) (M.edgeInv hM d₀)
      (M.edgeInv_ne_one hM d₀) (M.edgeInv_sq hM d₀)).faceOf_surjective f
    rw [RibbonGraph.faceDegree_faceOf_eq_minimalPeriod, RibbonGraph.facePerm_cayleyMap, hzy]
    exact minimalPeriod_mulRight (M.faceGen hM d₀) g
  · obtain ⟨g, rfl⟩ := (RibbonGraph.cayleyMap (M.vertexGen hM d₀) (M.edgeInv hM d₀)
      (M.edgeInv_ne_one hM d₀) (M.edgeInv_sq hM d₀)).vertexOf_surjective v
    rw [RibbonGraph.vertexDegree_vertexOf_eq_minimalPeriod, RibbonGraph.rot_cayleyMap]
    exact minimalPeriod_mulRight (M.vertexGen hM d₀) g

/-- In a regular map, `orderOf M.rot = orderOf (M.vertexGen hM d₀)`. -/
theorem orderOf_rot_eq_orderOf_vertexGen {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D) :
    orderOf M.rot = orderOf (M.vertexGen hM d₀) := by
  classical
  let f := isoCayleyMap hM d₀
  let e : M.D ≃ M.Aut := f.dart
  have hconj : e.permCongrHom M.rot = Equiv.mulRight (M.vertexGen hM d₀) := f.permCongr_rot
  rw [orderOf_eq_orderOf_iff]
  intro n
  have h1 : M.rot ^ n = 1 ↔ (Equiv.mulRight (M.vertexGen hM d₀) : Equiv.Perm M.Aut) ^ n = 1 := by
    rw [← hconj, ← map_pow]
    exact ⟨fun h ↦ by rw [h, map_one], fun h ↦ e.permCongrHom.injective (h.trans (map_one _).symm)⟩
  rw [h1, mulRight_pow]
  refine ⟨fun h ↦ by simpa using DFunLike.congr_fun h (1 : M.Aut), fun h ↦ ?_⟩
  rw [h]; ext x; simp

/-- Every vertex of a `K_r^{(t)}` embedding has degree `(r - 1) * t`. -/
theorem vertexDegree_eq_of_completeMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hC : IsCompleteMultigraph M r t) (u : M.Vertex) :
    M.vertexDegree u = (r - 1) * t := by
  rw [M.vertexDegree_def]
  have hpart : (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = u) =
      (Finset.univ.erase u).biUnion fun v ↦
        Finset.univ.filter fun d : M.D ↦ M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase]
    exact ⟨fun hu ↦ ⟨M.vertexOf (M.edgeRev d), ⟨(hu ▸ hC.2.1 d).symm, trivial⟩, hu, rfl⟩,
      fun ⟨_, _, hu, _⟩ ↦ hu⟩
  rw [hpart, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun v hv ↦ hC.2.2 u v (Finset.ne_of_mem_erase hv).symm,
      Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, ← M.vertexCount_def, hC.1]
  · intro v₁ _ v₂ _ hne
    exact Finset.disjoint_left.mpr fun d h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)

/-- A `K_r^{(t)}` embedding has `r * (r - 1) * t` darts. -/
theorem card_D_eq_of_completeMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hC : IsCompleteMultigraph M r t) : Fintype.card M.D = r * (r - 1) * t := by
  rw [← M.sum_vertexDegree,
    Finset.sum_congr rfl fun u _ ↦ vertexDegree_eq_of_completeMultigraph hC u,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← M.vertexCount_def, hC.1, mul_assoc]

/-- Twice the edge count of a `K_r^{(t)}` embedding equals `r * (r - 1) * t`. -/
theorem two_mul_edgeCount_eq_of_completeMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hC : IsCompleteMultigraph M r t) : 2 * M.edgeCount = r * (r - 1) * t :=
  M.two_mul_edgeCount.trans (card_D_eq_of_completeMultigraph hC)

/-- A `K_r^{(t)}` embedding has `r * (r - 1) * t / 2` edges. -/
theorem edgeCount_eq_of_completeMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hC : IsCompleteMultigraph M r t) : M.edgeCount = r * (r - 1) * t / 2 := by
  have h := two_mul_edgeCount_eq_of_completeMultigraph hC; omega

/-- The automorphism group of an orientably-regular `K_r^{(t)}` embedding has order
`r * (r - 1) * t`. -/
theorem card_aut_eq_of_completeMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) :
    Nat.card M.Aut = r * (r - 1) * t :=
  (M.isRegular_iff_card_aut.mp hM.1).2.trans (card_D_eq_of_completeMultigraph hM.2)

/-- The vertex rotation generator of an orientably-regular `K_r^{(t)}` embedding has order
`(r - 1) * t`. -/
theorem orderOf_vertexGen_eq_of_completeMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D) :
    orderOf (M.vertexGen hM.1 d₀) = (r - 1) * t :=
  ((schlafliType_of_isRegular hM.1 d₀).2 (M.vertexOf d₀)).symm.trans
    (vertexDegree_eq_of_completeMultigraph hM.2 (M.vertexOf d₀))

/-- In an orientably-regular `K_r^{(t)}` embedding,
`M.faceCount * orderOf (M.faceGen hM.1 d₀) = r * (r - 1) * t`. -/
theorem faceCount_mul_orderOf_faceGen_eq_of_completeMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D) :
    M.faceCount * orderOf (M.faceGen hM.1 d₀) = r * (r - 1) * t := by
  classical
  have hf := isoCayleyMap hM.1 d₀
  have hzy : M.edgeInv hM.1 d₀ * (M.vertexGen hM.1 d₀)⁻¹ = M.faceGen hM.1 d₀ := by
    rw [M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀, mul_inv_cancel_right]
  rw [hf.faceCount_eq, ← hzy, RibbonGraph.faceCount_cayleyMap_mul_orderOf,
    ← Nat.card_eq_fintype_card, card_aut_eq_of_completeMultigraph hM]

/-- In a regular map `M` with base dart `d₀`, the stabilizer of `M.vertexOf d₀` in `M.Aut` is
`Subgroup.zpowers (M.vertexGen hM d₀)`. -/
theorem autVertexAct_eq_self_iff_mem_zpowers {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D)
    (g : M.Aut) :
    autVertexAct M g (M.vertexOf d₀) = M.vertexOf d₀ ↔
      g ∈ Subgroup.zpowers (M.vertexGen hM d₀) := by
  classical
  let f := isoCayleyMap hM d₀
  let a : M.Aut := f.dart (g.dart d₀)
  let b : M.Aut := f.dart d₀
  have h1 : b = 1 := by
    change (M.autEvalEquiv hM d₀).symm d₀ = 1
    apply (M.autEvalEquiv hM d₀).injective
    rw [Equiv.apply_symm_apply, RibbonGraph.autEvalEquiv_apply, RibbonGraph.Aut.one_dart,
      Equiv.Perm.one_apply]
  have hg : a = g := by
    change (M.autEvalEquiv hM d₀).symm (g.dart d₀) = g
    rw [← RibbonGraph.autEvalEquiv_apply hM d₀ g]
    exact (M.autEvalEquiv hM d₀).symm_apply_apply g
  rw [autVertexAct_vertexOf, ← f.vertexEquiv.injective.eq_iff, f.vertexEquiv_vertexOf,
    f.vertexEquiv_vertexOf]
  exact (vertexOf_cayleyMap_eq_iff a b).trans (by rw [hg, h1, mul_one, Subgroup.inv_mem_iff])

/-- A subgroup `K ≤ M.Aut` acts regularly on `M.Vertex` iff `K` is a complement to
`Subgroup.zpowers (M.vertexGen hM d₀)`. -/
theorem isRegularVertexSubgroup_iff_isComplement' {M : RibbonGraph.{u}} (hM : M.IsRegular)
    (d₀ : M.D) (K : Subgroup M.Aut) :
    IsRegularVertexSubgroup M K ↔ K.IsComplement' (Subgroup.zpowers (M.vertexGen hM d₀)) := by
  let v₀ := M.vertexOf d₀
  have htrans : ∀ v : M.Vertex, ∃ g : M.Aut, autVertexAct M g v₀ = v := fun v ↦ by
    obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
    exact ⟨(M.autEvalEquiv hM d₀).symm d,
      by rw [autVertexAct_vertexOf, M.autEvalEquiv_symm_dart_apply]⟩
  have hstab : ∀ a b : M.Aut, autVertexAct M a v₀ = autVertexAct M b v₀ ↔
      a⁻¹ * b ∈ Subgroup.zpowers (M.vertexGen hM d₀) := fun a b ↦ by
    rw [← autVertexAct_eq_self_iff_mem_zpowers hM d₀]
    refine ⟨fun h ↦ by rw [autVertexAct_mul, ← h, ← autVertexAct_mul, inv_mul_cancel,
        autVertexAct_one],
      fun h ↦ by
        have h' := congrArg (autVertexAct M a) h
        rw [← autVertexAct_mul, mul_inv_cancel_left] at h'; exact h'.symm⟩
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
  constructor
  · intro ⟨_, hreg⟩ g
    obtain ⟨k, hk, huniq⟩ := hreg v₀ (autVertexAct M g v₀)
    exact ⟨k, (hstab k.1 g).mp hk, fun k' hk' ↦ huniq k' ((hstab k'.1 g).mpr hk')⟩
  · intro hcomp
    refine ⟨⟨v₀⟩, fun u v ↦ ?_⟩
    obtain ⟨gu, rfl⟩ := htrans u; obtain ⟨gv, rfl⟩ := htrans v
    obtain ⟨ku, hku, _⟩ := hcomp gu; obtain ⟨kv, hkv, hkv_u⟩ := hcomp gv
    have hku' : autVertexAct M ku.1 v₀ = autVertexAct M gu v₀ := (hstab _ _).mpr hku
    have hkv' : autVertexAct M kv.1 v₀ = autVertexAct M gv v₀ := (hstab _ _).mpr hkv
    refine ⟨kv * ku⁻¹, ?_, fun k hk ↦ ?_⟩
    · change autVertexAct M (kv.1 * ku.1⁻¹) (autVertexAct M gu v₀) = autVertexAct M gv v₀
      rw [← hku', ← autVertexAct_mul, mul_assoc, inv_mul_cancel, mul_one, hkv']
    · have hprod : autVertexAct M (k * ku).1 v₀ = autVertexAct M gv v₀ := by
        rw [Subgroup.coe_mul, autVertexAct_mul, hku', hk]
      exact eq_mul_inv_of_mul_eq (hkv_u (k * ku) ((hstab _ _).mp hprod))

/-- A regular map `M` is a Cayley map iff `Subgroup.zpowers (M.vertexGen hM d₀)` has a complement
in `M.Aut`. -/
theorem isCayleyMap_iff_exists_complement {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D) :
    IsCayleyMap M ↔ ∃ K : Subgroup M.Aut, K.IsComplement' (Subgroup.zpowers (M.vertexGen hM d₀)) :=
  exists_congr (isRegularVertexSubgroup_iff_isComplement' hM d₀)

/-- A regular map `M` is a balanced Cayley map iff `Subgroup.zpowers (M.vertexGen hM d₀)` has a
normal complement in `M.Aut`. -/
theorem isBalancedCayleyMap_iff_exists_normal_complement {M : RibbonGraph.{u}} (hM : M.IsRegular)
    (d₀ : M.D) :
    IsBalancedCayleyMap M ↔
      ∃ K : Subgroup M.Aut, K.Normal ∧ K.IsComplement' (Subgroup.zpowers (M.vertexGen hM d₀)) :=
  exists_congr fun K ↦ and_congr_right fun _ ↦ isRegularVertexSubgroup_iff_isComplement' hM d₀ K

private theorem isComplement'_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {A B : Subgroup G} :
    (A.map e.toMonoidHom).IsComplement' (B.map e.toMonoidHom) ↔ A.IsComplement' B := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement'_def,
    Subgroup.isComplement_iff_bijective, Subgroup.isComplement_iff_bijective]
  let p : A × B ≃ (A.map e.toMonoidHom) × (B.map e.toMonoidHom) :=
    Equiv.prodCongr (e.subgroupMap A).toEquiv (e.subgroupMap B).toEquiv
  have hcomp : (fun q : (A.map e.toMonoidHom) × (B.map e.toMonoidHom) ↦ (q.1 : H) * (q.2 : H)) ∘ p =
      e.toEquiv ∘ (fun q : A × B ↦ (q.1 : G) * (q.2 : G)) := by
    ext ⟨a, b⟩; exact (map_mul e a.1 b.1).symm
  rw [← Equiv.bijective_comp p, hcomp, Equiv.comp_bijective]

/-- Cayley-map characterization directly on `RibbonGraph.cayleyMap y z`. -/
theorem isCayleyMap_cayleyMap_iff {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {y z : G} (hz_ne : z ≠ 1) (hz_sq : z ^ 2 = 1) (hgen : Subgroup.closure {y, z} = ⊤) :
    IsCayleyMap (RibbonGraph.cayleyMap y z hz_ne hz_sq) ↔
      ∃ K : Subgroup G, K.IsComplement' (Subgroup.zpowers y) := by
  let M := RibbonGraph.cayleyMap y z hz_ne hz_sq
  have hM : M.IsRegular := RibbonGraph.isRegular_cayleyMap y z hz_ne hz_sq hgen
  let e : M.Aut ≃* G := RibbonGraph.autMulEquivCayleyMap y z hz_ne hz_sq hgen
  have hy : (Subgroup.zpowers (M.vertexGen hM (1 : G))).map e.toMonoidHom = Subgroup.zpowers y := by
    rw [MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      RibbonGraph.autMulEquivCayleyMap_vertexGen]
  rw [isCayleyMap_iff_exists_complement hM (1 : G)]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K.map e.toMonoidHom, hy ▸ (isComplement'_map_mulEquiv e).mpr hK⟩,
    fun ⟨K, hK⟩ ↦ ⟨K.map e.symm.toMonoidHom, (isComplement'_map_mulEquiv e).mp ?_⟩⟩
  have hK' : (K.map e.symm.toMonoidHom).map e.toMonoidHom = K := by ext g; simp
  rwa [hK', hy]

/-- Balanced Cayley-map characterization directly on `RibbonGraph.cayleyMap y z`. -/
theorem isBalancedCayleyMap_cayleyMap_iff {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {y z : G} (hz_ne : z ≠ 1) (hz_sq : z ^ 2 = 1) (hgen : Subgroup.closure {y, z} = ⊤) :
    IsBalancedCayleyMap (RibbonGraph.cayleyMap y z hz_ne hz_sq) ↔
      ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (Subgroup.zpowers y) := by
  let M := RibbonGraph.cayleyMap y z hz_ne hz_sq
  have hM : M.IsRegular := RibbonGraph.isRegular_cayleyMap y z hz_ne hz_sq hgen
  let e : M.Aut ≃* G := RibbonGraph.autMulEquivCayleyMap y z hz_ne hz_sq hgen
  have hy : (Subgroup.zpowers (M.vertexGen hM (1 : G))).map e.toMonoidHom = Subgroup.zpowers y := by
    rw [MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      RibbonGraph.autMulEquivCayleyMap_vertexGen]
  rw [isBalancedCayleyMap_iff_exists_normal_complement hM (1 : G)]
  refine ⟨fun ⟨K, hN, hK⟩ ↦ ⟨K.map e.toMonoidHom, hN.map e.toMonoidHom e.surjective,
      hy ▸ (isComplement'_map_mulEquiv e).mpr hK⟩,
    fun ⟨K, hN, hK⟩ ↦ ⟨K.map e.symm.toMonoidHom, hN.map e.symm.toMonoidHom e.symm.surjective,
      (isComplement'_map_mulEquiv e).mp ?_⟩⟩
  have hK' : (K.map e.symm.toMonoidHom).map e.toMonoidHom = K := by ext g; simp
  rwa [hK', hy]

end CayleyCharacterization

/-! ### 4. Quotient by `N = ⟨y^{r-1}⟩`, Centrality for `r ≥ 3`, and Converse Lifts (Section 3) -/

section QuotientAndLift

private theorem params_bounds_of_dart {M : RibbonGraph.{u}} {r t : ℕ}
    (hC : IsCompleteMultigraph M r t) (d₀ : M.D) : 2 ≤ r ∧ 1 ≤ t := by
  have hpos : 0 < r * (r - 1) * t := by
    rw [← card_D_eq_of_completeMultigraph hC]; exact Fintype.card_pos_iff.mpr ⟨d₀⟩
  have h1 : 0 < r - 1 := by
    by_contra h
    have : r - 1 = 0 := by omega
    rw [this, mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have h2 : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    rw [this, mul_zero] at hpos; exact lt_irrefl 0 hpos
  omega

private theorem dvd_of_zpow_mem_zpowers_pow {G : Type*} [Group G] {y : G} {r t : ℕ}
    (hord : orderOf y = (r - 1) * t) {a : ℤ} (hmem : y ^ a ∈ Subgroup.zpowers (y ^ (r - 1))) :
    ((r - 1 : ℕ) : ℤ) ∣ a := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hpow : y ^ (a - ((r - 1 : ℕ) : ℤ) * m) = 1 := by
    rw [zpow_sub, zpow_mul, zpow_natCast, hm, mul_inv_cancel]
  rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hpow
  have h1 : ((r - 1 : ℕ) : ℤ) ∣ a - ((r - 1 : ℕ) : ℤ) * m :=
    dvd_trans ⟨(t : ℤ), by push_cast; rfl⟩ hpow
  simpa using dvd_add h1 (dvd_mul_right ((r - 1 : ℕ) : ℤ) m)

private theorem eq_of_dvd_sub_lt {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hdvd : (n : ℤ) ∣ (a : ℤ) - b) : a = b := by
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℤ) * c ≤ -(n : ℤ) := by
        simpa using Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (by omega)
      omega
    · have : (n : ℤ) ≤ (n : ℤ) * c := by
        simpa using Int.mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ c by omega) (by omega)
      omega
  subst hc0; rw [mul_zero] at hc; omega

private theorem mem_ker_of_zpowers_fix_edgeRev {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D) {g : M.Aut}
    (hgY : g ∈ Subgroup.zpowers (M.vertexGen hM.1 d₀))
    (hfix : autVertexAct M g (M.vertexOf (M.edgeRev d₀)) = M.vertexOf (M.edgeRev d₀)) :
    g ∈ (autVertexActHom M).ker := by
  obtain ⟨_, ht⟩ := params_bounds_of_dart hM.2 d₀
  let y := M.vertexGen hM.1 d₀
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgY
  rw [MonoidHom.mem_ker]; ext v; rw [autVertexActHom_apply, Equiv.Perm.one_apply]
  by_cases hv : v = M.vertexOf d₀
  · rw [hv, (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ _).mpr (Subgroup.zpow_mem_zpowers y m)]
  · obtain ⟨d, hd⟩ := Finset.card_pos.mp (by rw [hM.2.2.2 _ v (Ne.symm hv)]; omega)
    rw [Finset.mem_filter] at hd
    let a := (M.autEvalEquiv hM.1 d₀).symm d
    have haY : a ∈ Subgroup.zpowers y := by
      rw [← autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀, autVertexAct_vertexOf,
        M.autEvalEquiv_symm_dart_apply]
      exact hd.2.1
    obtain ⟨k, hka⟩ := Subgroup.mem_zpowers_iff.mp haY
    have hv_eq : autVertexAct M (y ^ k) (M.vertexOf (M.edgeRev d₀)) = v := by
      rw [hka, autVertexAct_vertexOf, a.map_edgeRev, M.autEvalEquiv_symm_dart_apply]; exact hd.2.2
    have hcomm : y ^ m * y ^ k = y ^ k * y ^ m := by rw [← zpow_add, add_comm, zpow_add]
    rw [← hv_eq, ← autVertexAct_mul, hcomm, autVertexAct_mul, hfix]

/-- The subgroup `N = ⟨y^{r-1}⟩` has order `t`. -/
theorem card_zpowers_vertexGen_pow {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D) :
    Nat.card (Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1))) = t := by
  obtain ⟨hr, _⟩ := params_bounds_of_dart hM.2 d₀
  rw [Nat.card_zpowers, orderOf_pow' _ (by omega : r - 1 ≠ 0),
    orderOf_vertexGen_eq_of_completeMultigraph hM d₀,
    Nat.gcd_mul_right_left, Nat.mul_div_cancel_left t (by omega)]

/-- In an orientably-regular embedding of `K_r^{(t)}`, `⟨y^{r-1}⟩` equals the kernel of the
automorphism action on vertices. -/
theorem zpowers_vertexGen_pow_eq_ker_autVertexActHom {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D) :
    Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1)) = (autVertexActHom M).ker := by
  classical
  obtain ⟨hr, ht⟩ := params_bounds_of_dart hM.2 d₀
  let y := M.vertexGen hM.1 d₀; let v₀ := M.vertexOf d₀; let v₁ := M.vertexOf (M.edgeRev d₀)
  let Stab₁ : Subgroup M.Aut :=
    { carrier := {g | autVertexAct M g v₀ = v₀ ∧ autVertexAct M g v₁ = v₁}
      one_mem' := ⟨autVertexAct_one M v₀, autVertexAct_one M v₁⟩
      mul_mem' := fun ha hb ↦ ⟨by rw [autVertexAct_mul, hb.1, ha.1],
        by rw [autVertexAct_mul, hb.2, ha.2]⟩
      inv_mem' := fun {a} ha ↦
        ⟨by have h := congrArg (autVertexAct M a⁻¹) ha.1
            rwa [← autVertexAct_mul, inv_mul_cancel, autVertexAct_one, eq_comm] at h,
         by have h := congrArg (autVertexAct M a⁻¹) ha.2
            rwa [← autVertexAct_mul, inv_mul_cancel, autVertexAct_one, eq_comm] at h⟩ }
  have hStab_card : Nat.card Stab₁ = t := by
    let S := Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v₀ ∧ M.vertexOf (M.edgeRev d) = v₁
    let e : Stab₁ ≃ S :=
      { toFun := fun g ↦ ⟨g.1.dart d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← autVertexAct_vertexOf]; exact g.2.1,
          by rw [← g.1.map_edgeRev, ← autVertexAct_vertexOf]; exact g.2.2⟩⟩
        invFun := fun d ↦ ⟨(M.autEvalEquiv hM.1 d₀).symm d.1,
          by rw [autVertexAct_vertexOf, M.autEvalEquiv_symm_dart_apply]
             exact (Finset.mem_filter.mp d.2).2.1,
          by rw [autVertexAct_vertexOf, ((M.autEvalEquiv hM.1 d₀).symm d.1).map_edgeRev,
               M.autEvalEquiv_symm_dart_apply]
             exact (Finset.mem_filter.mp d.2).2.2⟩
        left_inv := fun g ↦ Subtype.ext <| by
          dsimp only
          rw [← RibbonGraph.autEvalEquiv_apply hM.1 d₀ g.1]
          exact (M.autEvalEquiv hM.1 d₀).symm_apply_apply g.1
        right_inv := fun d ↦ Subtype.ext (M.autEvalEquiv_symm_dart_apply hM.1 d₀ d.1) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hM.2.2.2 v₀ v₁ (hM.2.2.1 d₀)]
  have hStab_le : Stab₁ ≤ Subgroup.zpowers (y ^ (r - 1)) := by
    intro g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      ((autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ g).mp hg.1)
    have hpow : (⟨y ^ k, hg⟩ : Stab₁) ^ t = 1 := by
      rw [← hStab_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hpow' : (y ^ k) ^ (t : ℤ) = 1 := by
      have hv := congrArg Subtype.val hpow
      rw [Subgroup.coe_pow, OneMemClass.coe_one] at hv
      rwa [zpow_natCast]
    rw [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one,
      orderOf_vertexGen_eq_of_completeMultigraph hM d₀, Nat.cast_mul] at hpow'
    obtain ⟨m, hm⟩ := (mul_dvd_mul_iff_right (by omega : (t : ℤ) ≠ 0)).mp hpow'
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← zpow_natCast, ← zpow_mul, ← hm]⟩
  have hStab_eq : Stab₁ = Subgroup.zpowers (y ^ (r - 1)) :=
    Subgroup.eq_of_le_of_card_ge hStab_le (by rw [hStab_card, card_zpowers_vertexGen_pow hM d₀])
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    have hyr : y ^ (r - 1) ∈ Stab₁ := hStab_eq.symm ▸ Subgroup.mem_zpowers _
    exact mem_ker_of_zpowers_fix_edgeRev hM d₀ (pow_mem (Subgroup.mem_zpowers y) _) hyr.2
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hgS : g ∈ Stab₁ :=
      ⟨by rw [← autVertexActHom_apply, hg, Equiv.Perm.one_apply],
       by rw [← autVertexActHom_apply, hg, Equiv.Perm.one_apply]⟩
    exact hStab_eq ▸ hgS

/-- The cyclic subgroup `N = ⟨y^{r-1}⟩` is normal in `M.Aut`. -/
theorem normal_zpowers_vertexGen_pow {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D) :
    (Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1))).Normal := by
  rw [zpowers_vertexGen_pow_eq_ker_autVertexActHom hM d₀]; exact MonoidHom.normal_ker _

/-- The edge involution `z` does not belong to `N = ⟨y^{r-1}⟩`. -/
theorem edgeInv_notMem_zpowers_vertexGen_pow {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D) :
    M.edgeInv hM.1 d₀ ∉ Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1)) := by
  rw [zpowers_vertexGen_pow_eq_ker_autVertexActHom hM d₀, MonoidHom.mem_ker]
  intro h
  have hv := DFunLike.congr_fun h (M.vertexOf d₀)
  rw [autVertexActHom_apply, autVertexAct_vertexOf, RibbonGraph.edgeInv_dart_apply,
    Equiv.Perm.one_apply] at hv
  exact hM.2.2.1 d₀ hv.symm

/-- **Centrality of `N = ⟨y^{r-1}⟩` for `r ≥ 3`** (Section 3): because `K_r` is non-bipartite for
`r ≥ 3`, the kernel `N = ⟨y^{r-1}⟩` lies in the center of `M.Aut`. -/
theorem zpowers_vertexGen_pow_le_center {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (hr : 3 ≤ r) (d₀ : M.D) :
    Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1)) ≤ Subgroup.center M.Aut := by
  obtain ⟨_, ht⟩ := params_bounds_of_dart hM.2 d₀
  let y := M.vertexGen hM.1 d₀; let z := M.edgeInv hM.1 d₀
  let N := Subgroup.zpowers (y ^ (r - 1))
  have hN : N.Normal := normal_zpowers_vertexGen_pow hM d₀
  let K : Subgroup M.Aut := Subgroup.centralizer (N : Set M.Aut)
  have hK_norm : K.Normal := Subgroup.normal_centralizer
  have hyK : y ∈ K := by
    rw [Subgroup.mem_centralizer_iff]
    intro n hn
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    rw [← zpow_natCast y (r - 1), ← zpow_mul, ← zpow_add_one, add_comm, zpow_one_add]
  have hz_inv : z⁻¹ = z := inv_eq_iff_mul_eq_one.mpr (by rw [← sq]; exact M.edgeInv_sq hM.1 d₀)
  have hzK : z ∈ K := by
    by_contra hz_not
    have hcov : ∀ g : M.Aut, g ∈ K ∨ z * g ∈ K := fun g ↦ by
      have hg : g ∈ Subgroup.closure {y, z} := M.closure_vertexGen_edgeInv_eq_top hM.1 d₀ ▸ trivial
      refine Subgroup.closure_induction (fun x hx ↦ ?_) (Or.inl (one_mem K))
        (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hg
      · rcases hx with rfl | rfl
        · exact Or.inl hyK
        · exact Or.inr (by rw [← sq, M.edgeInv_sq hM.1 d₀]; exact one_mem K)
      · rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (mul_mem ha hb)
        · exact Or.inr (by
            have : z * (a * b) = (z * a * z⁻¹) * (z * b) := by group
            rw [this]; exact mul_mem (hK_norm.conj_mem a ha z) hb)
        · exact Or.inr (by rw [← mul_assoc]; exact mul_mem ha hb)
        · refine Or.inl ?_
          have h1 : a * b = (z * (z * a) * z⁻¹) * (z * b) := by
            rw [hz_inv]
            calc a * b = 1 * a * (1 * b) := by simp
              _ = (z * z) * a * ((z * z) * b) := by rw [← sq, M.edgeInv_sq hM.1 d₀]
              _ = z * (z * a) * z * (z * b) := by group
          rw [h1]; exact mul_mem (hK_norm.conj_mem _ ha z) hb
      · rcases ha with ha | ha
        · exact Or.inl (inv_mem ha)
        · exact Or.inr (by
            have : z * a⁻¹ = z * (z * a)⁻¹ * z⁻¹ := by rw [hz_inv]; group
            rw [this]; exact hK_norm.conj_mem _ (inv_mem ha) z)
    have hgz : ∀ g : M.Aut, g * z ∈ K ↔ g ∉ K := fun g ↦ by
      have hcomm : g * z ∈ K ↔ z * g ∈ K :=
        ⟨fun h ↦ by simpa [mul_assoc] using hK_norm.conj_mem _ h g⁻¹,
         fun h ↦ by simpa [mul_assoc] using hK_norm.conj_mem _ h g⟩
      rw [hcomm]
      exact ⟨fun hzg hg ↦ hz_not (by simpa [mul_assoc] using mul_mem hzg (inv_mem hg)),
        fun hnot ↦ (hcov g).resolve_left hnot⟩
    let v₀ := M.vertexOf d₀
    let c : M.Vertex → Prop := fun v ↦ ∃ g : M.Aut, autVertexAct M g v₀ = v ∧ g ∈ K
    have hc_iff : ∀ g : M.Aut, c (autVertexAct M g v₀) ↔ g ∈ K := fun g ↦ by
      refine ⟨fun ⟨g', hg', hg'K⟩ ↦ ?_, fun hgK ↦ ⟨g, rfl, hgK⟩⟩
      have hmemY : g'⁻¹ * g ∈ Subgroup.zpowers y := by
        rw [← autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀, autVertexAct_mul, ← hg',
          ← autVertexAct_mul, inv_mul_cancel, autVertexAct_one]
      simpa [mul_assoc] using mul_mem hg'K ((Subgroup.zpowers_le.mpr hyK) hmemY)
    have hadj : ∀ u v : M.Vertex, u ≠ v → (c u ↔ ¬ c v) := fun u v huv ↦ by
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by rw [hM.2.2.2 u v huv]; omega)
      rw [Finset.mem_filter] at hd
      let g := (M.autEvalEquiv hM.1 d₀).symm d
      have hu : autVertexAct M g v₀ = u := by
        rw [autVertexAct_vertexOf, M.autEvalEquiv_symm_dart_apply]; exact hd.2.1
      have hv : autVertexAct M (g * z) v₀ = v := by
        rw [autVertexAct_vertexOf, RibbonGraph.Aut.mul_dart, Equiv.Perm.mul_apply,
          RibbonGraph.edgeInv_dart_apply, g.map_edgeRev, M.autEvalEquiv_symm_dart_apply]
        exact hd.2.2
      rw [← hu, ← hv, hc_iff, hc_iff, hgz]; tauto
    let e := Fintype.equivFinOfCardEq (M.vertexCount_def ▸ hM.2.1)
    let u₁ := e.symm ⟨0, by omega⟩; let u₂ := e.symm ⟨1, by omega⟩; let u₃ := e.symm ⟨2, by omega⟩
    have h12 := hadj u₁ u₂ (e.symm.injective.ne (Fin.ne_of_val_ne (by simp)))
    have h23 := hadj u₂ u₃ (e.symm.injective.ne (Fin.ne_of_val_ne (by simp)))
    have h13 := hadj u₁ u₃ (e.symm.injective.ne (Fin.ne_of_val_ne (by simp)))
    by_cases h2 : c u₂
    · exact h12.mp (h13.mpr (h23.mp h2)) h2
    · exact h2 (h23.mpr (h13.mp (h12.mpr h2)))
  have hK_top : K = ⊤ := by
    rw [eq_top_iff, ← M.closure_vertexGen_edgeInv_eq_top hM.1 d₀, Subgroup.closure_le]
    rintro x (rfl | rfl) <;> assumption
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro g
  have hgK : g ∈ K := hK_top ▸ Subgroup.mem_top g
  exact (Subgroup.mem_centralizer_iff.mp hgK n hn).symm

/-- **Converse lift criterion (direct coset form)**: `cayleyMap y z` is an orientably-regular
embedding of `K_r^{(t)}` when `|G| = r(r-1)t`, `orderOf y = (r-1)t`, `N = ⟨y^{r-1}⟩` is normal,
`z ∉ ⟨y⟩`, and the cosets `(y^m * z) • ⟨y⟩` (`0 ≤ m < r - 1`) are pairwise distinct. -/
theorem isOrientablyRegularCompleteMultigraph_cayleyMap_of_cosets {G : Type u} [Group G]
    [Fintype G] [DecidableEq G] {y z : G} (hz_ne : z ≠ 1) (hz_sq : z ^ 2 = 1)
    (hgen : Subgroup.closure {y, z} = ⊤) {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hcard : Nat.card G = r * (r - 1) * t) (hord : orderOf y = (r - 1) * t)
    (hN : (Subgroup.zpowers (y ^ (r - 1))).Normal) (hz_notMem : z ∉ Subgroup.zpowers y)
    (hdist : ∀ m₁ m₂ : ℕ, m₁ < r - 1 → m₂ < r - 1 →
      (y ^ m₁ * z)⁻¹ * (y ^ m₂ * z) ∈ Subgroup.zpowers y → m₁ = m₂) :
    IsOrientablyRegularCompleteMultigraph (RibbonGraph.cayleyMap y z hz_ne hz_sq) r t := by
  have hreg := RibbonGraph.isRegular_cayleyMap y z hz_ne hz_sq hgen
  have hvcount : (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexCount = r := by
    have h := RibbonGraph.vertexCount_cayleyMap_mul_orderOf y z hz_ne hz_sq
    rw [hord, ← Nat.card_eq_fintype_card, hcard, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) ht) h
  have hloop : ∀ d : G, (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf d ≠
      (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf
        ((RibbonGraph.cayleyMap y z hz_ne hz_sq).edgeRev d) := fun d hd ↦ by
    have h := (vertexOf_cayleyMap_eq_iff d (d * z)).mp hd
    rw [inv_mul_cancel_left] at h; exact hz_notMem h
  have hmod_vert : ∀ k : ℕ,
      (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (y ^ k * z) =
        (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (y ^ (k % (r - 1)) * z) := fun k ↦ by
    rw [vertexOf_cayleyMap_eq_iff]
    have hconj : z⁻¹ * (y ^ (r - 1)) ^ (k / (r - 1)) * z ∈ Subgroup.zpowers (y ^ (r - 1)) := by
      simpa using hN.conj_mem _ (pow_mem (Subgroup.mem_zpowers _) (k / (r - 1))) z⁻¹
    have hY : z⁻¹ * (y ^ (r - 1)) ^ (k / (r - 1)) * z ∈ Subgroup.zpowers y :=
      (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers y) (r - 1))) hconj
    have heq : (y ^ k * z)⁻¹ * (y ^ (k % (r - 1)) * z) =
        (z⁻¹ * (y ^ (r - 1)) ^ (k / (r - 1)) * z)⁻¹ := by
      have hk : y ^ k = y ^ (k % (r - 1)) * (y ^ (r - 1)) ^ (k / (r - 1)) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [hk]; group
    rw [heq]; exact inv_mem hY
  have hbase : ∀ v : (RibbonGraph.cayleyMap y z hz_ne hz_sq).Vertex,
      v ≠ (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (1 : G) →
      (Finset.univ.filter fun d : (RibbonGraph.cayleyMap y z hz_ne hz_sq).D ↦
        (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf d =
          (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (1 : G) ∧
        (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf
          ((RibbonGraph.cayleyMap y z hz_ne hz_sq).edgeRev d) = v).card = t := by
    let img : Fin (r - 1) → (RibbonGraph.cayleyMap y z hz_ne hz_sq).Vertex :=
      fun m ↦ (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (y ^ m.1 * z)
    have himg_inj : Function.Injective img := fun m₁ m₂ hm ↦
      Fin.ext (hdist m₁.1 m₂.1 m₁.2 m₂.2 ((vertexOf_cayleyMap_eq_iff _ _).mp hm))
    have himg_ne : ∀ m : Fin (r - 1),
        img m ≠ (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (1 : G) := fun m hm ↦ by
      have h1 := (vertexOf_cayleyMap_eq_iff (y ^ m.1 * z) 1).mp hm
      rw [mul_one, Subgroup.inv_mem_iff] at h1
      exact hz_notMem (by
        simpa [mul_assoc] using mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers y) m.1)) h1)
    have hsurj_ne : ∀ v, v ≠ (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (1 : G) →
        ∃ m : Fin (r - 1), img m = v := by
      have hsub : Finset.univ.image img ⊆
          Finset.univ.erase ((RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (1 : G)) := by
        intro w hw; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨himg_ne m, Finset.mem_univ _⟩
      have hcard_eq : (Finset.univ.image img).card =
          (Finset.univ.erase ((RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (1 : G))).card := by
        rw [Finset.card_image_of_injective _ himg_inj, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← RibbonGraph.vertexCount_def, hvcount]
      have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      intro v hv
      have hmem : v ∈ Finset.univ.image img :=
        heq_set ▸ Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
      exact ⟨m, hm⟩
    intro v hv; obtain ⟨m, rfl⟩ := hsurj_ne v hv
    have hF : (Finset.univ : Finset (Fin t)).card =
        (Finset.univ.filter fun d : (RibbonGraph.cayleyMap y z hz_ne hz_sq).D ↦
          (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf d =
            (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (1 : G) ∧
          (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf
            ((RibbonGraph.cayleyMap y z hz_ne hz_sq).edgeRev d) = img m).card := by
      refine Finset.card_bij (fun (q : Fin t) _ ↦ (y ^ (m.1 + (r - 1) * q.1) : G)) ?_ ?_ ?_
      · intro q _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [vertexOf_cayleyMap_eq_iff, mul_one]
          exact inv_mem (pow_mem (Subgroup.mem_zpowers y) _)
        · change (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (y ^ (m.1 + (r - 1) * q.1) * z) =
            (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf (y ^ m.1 * z)
          rw [hmod_vert, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]
      · intro q₁ _ q₂ _ hpow
        have hlt : ∀ q : Fin t, m.1 + (r - 1) * q.1 < orderOf y := fun q ↦ by
          rw [hord]
          calc m.1 + (r - 1) * q.1 < (r - 1) + (r - 1) * q.1 := by omega
            _ = (r - 1) * (q.1 + 1) := by ring
            _ ≤ (r - 1) * t := Nat.mul_le_mul_left _ q.2
        have heq := pow_injOn_Iio_orderOf (hlt q₁) (hlt q₂) hpow
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < r - 1) (by omega))
      · intro d hd
        rw [Finset.mem_filter] at hd
        let d' : G := d
        have hdY : d' ∈ Subgroup.zpowers y := by
          have h := (vertexOf_cayleyMap_eq_iff d' 1).mp hd.2.1
          rwa [mul_one, Subgroup.inv_mem_iff] at h
        obtain ⟨k', hk'⟩ := Subgroup.mem_zpowers_iff.mp hdY
        have hord_pos : 0 < orderOf y := by rw [hord]; exact Nat.mul_pos (by omega) ht
        let k : ℕ := (k' % (orderOf y : ℤ)).toNat
        have hkZ : (k : ℤ) = k' % (orderOf y : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
        have hk_lt : k < (r - 1) * t := by
          rw [← hord]; exact Int.ofNat_lt.mp (hkZ ▸ Int.emod_lt_of_pos k' (by positivity))
        have hdk : y ^ k = d' := by rw [← hk', ← zpow_natCast, hkZ, zpow_mod_orderOf]
        have hm_eq : k % (r - 1) = m.1 := by
          apply hdist (k % (r - 1)) m.1 (Nat.mod_lt k (by omega)) m.2
          rw [← vertexOf_cayleyMap_eq_iff, ← hmod_vert k, hdk]; exact hd.2.2
        have hq_lt : k / (r - 1) < t := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])
        refine ⟨⟨k / (r - 1), hq_lt⟩, Finset.mem_univ _, ?_⟩
        rw [← hm_eq, Nat.mod_add_div]; exact hdk
    simpa using hF.symm
  refine ⟨hreg, hvcount, hloop, fun u v huv ↦ ?_⟩
  obtain ⟨(a : G), rfl⟩ := (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf_surjective u
  let f : (RibbonGraph.cayleyMap y z hz_ne hz_sq).Aut :=
    (RibbonGraph.autMulEquivCayleyMap y z hz_ne hz_sq hgen).symm a
  let oneD : (RibbonGraph.cayleyMap y z hz_ne hz_sq).D := (1 : G)
  have hf1 : f.vertexEquiv ((RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf oneD) =
      (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf a := by
    rw [f.vertexEquiv_vertexOf]
    congr 1
    change (((RibbonGraph.autMulEquivCayleyMap y z hz_ne hz_sq hgen).symm a).dart : Equiv.Perm G)
      (1 : G) = a
    rw [RibbonGraph.autMulEquivCayleyMap_symm_dart]; exact mul_one a
  have hv'_ne : f.vertexEquiv.symm v ≠ (RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf oneD :=
    fun h ↦ huv (by rw [← hf1, ← h, f.vertexEquiv.apply_symm_apply])
  have hbij := card_dart_filter_of_iso f
    ((RibbonGraph.cayleyMap y z hz_ne hz_sq).vertexOf oneD) (f.vertexEquiv.symm v)
  rw [hf1, f.vertexEquiv.apply_symm_apply] at hbij
  exact hbij.symm.trans (hbase _ hv'_ne)

/-- Quotienting `M.Aut` by any surjection `π : M.Aut →* Q` with kernel `⟨y^{r-1}⟩` yields an
orientably-regular embedding of the simple complete graph `K_r`. -/
theorem quotientHom_isOrientablyRegularCompleteMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D)
    {Q : Type u} [Group Q] [Fintype Q] [DecidableEq Q] (π : M.Aut →* Q)
    (hsurj : Function.Surjective π)
    (hker : π.ker = Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1)))
    (hπz_ne : π (M.edgeInv hM.1 d₀) ≠ 1) (hπz_sq : π (M.edgeInv hM.1 d₀) ^ 2 = 1) :
    IsOrientablyRegularCompleteMultigraph
      (RibbonGraph.cayleyMap (π (M.vertexGen hM.1 d₀)) (π (M.edgeInv hM.1 d₀)) hπz_ne hπz_sq)
      r 1 := by
  obtain ⟨hr, ht⟩ := params_bounds_of_dart hM.2 d₀
  let y := M.vertexGen hM.1 d₀; let z := M.edgeInv hM.1 d₀
  have hgenQ : Subgroup.closure {π y, π z} = ⊤ := by
    have hm := congrArg (Subgroup.map π) (M.closure_vertexGen_edgeInv_eq_top hM.1 d₀)
    simpa [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top_of_surjective π hsurj] using hm
  have hN_le_Y : π.ker ≤ Subgroup.zpowers y := by
    rw [hker, Subgroup.zpowers_le]; exact pow_mem (Subgroup.mem_zpowers y) (r - 1)
  have hcardQ : Nat.card Q = r * (r - 1) * 1 := by
    have hmul := Subgroup.index_mul_card π.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv,
      hker, card_zpowers_vertexGen_pow hM d₀, card_aut_eq_of_completeMultigraph hM] at hmul
    rw [mul_one]; exact Nat.eq_of_mul_eq_mul_right ht hmul
  have hpow1 : π y ^ (r - 1) = 1 := by
    rw [← map_pow]; exact MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_zpowers _)
  have hordQ : orderOf (π y) = (r - 1) * 1 := by
    rw [mul_one]
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow1) ?_
    have hmem : y ^ (orderOf (π y) : ℤ) ∈ Subgroup.zpowers (y ^ (r - 1)) := by
      rw [← hker, MonoidHom.mem_ker, zpow_natCast, map_pow, pow_orderOf_eq_one]
    exact Int.ofNat_dvd.mp (dvd_of_zpow_mem_zpowers_pow
      (orderOf_vertexGen_eq_of_completeMultigraph hM d₀) hmem)
  have hNQ : (Subgroup.zpowers (π y ^ (r - 1))).Normal := by
    rw [hpow1, Subgroup.zpowers_one_eq_bot]; infer_instance
  have hπz_not : π z ∉ Subgroup.zpowers (π y) := by
    intro hmem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hzk : z * (y ^ k)⁻¹ ∈ Subgroup.zpowers y := hN_le_Y <| by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk, mul_inv_cancel]
    have hzY : z ∈ Subgroup.zpowers y := by
      simpa [mul_assoc] using mul_mem hzk (Subgroup.zpow_mem_zpowers y k)
    have hv := (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ z).mpr hzY
    rw [autVertexAct_vertexOf, RibbonGraph.edgeInv_dart_apply] at hv
    exact hM.2.2.1 d₀ hv.symm
  refine isOrientablyRegularCompleteMultigraph_cayleyMap_of_cosets hπz_ne hπz_sq hgenQ hr le_rfl
    hcardQ hordQ hNQ hπz_not fun m₁ m₂ hm₁ hm₂ hmem ↦ ?_
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hcos : (y ^ m₁ * z)⁻¹ * (y ^ m₂ * z) ∈ Subgroup.zpowers y := by
    have h1 : (y ^ m₁ * z)⁻¹ * (y ^ m₂ * z) * (y ^ k)⁻¹ ∈ Subgroup.zpowers y := hN_le_Y <| by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_pow,
        map_pow, map_zpow, hk, mul_inv_cancel]
    simpa [mul_assoc] using mul_mem h1 (Subgroup.zpow_mem_zpowers y k)
  have hv_eq : autVertexAct M (y ^ m₁ * z) (M.vertexOf d₀) =
      autVertexAct M (y ^ m₂ * z) (M.vertexOf d₀) := by
    have h := (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ _).mpr hcos
    have h' := congrArg (autVertexAct M (y ^ m₁ * z)) h
    rw [← autVertexAct_mul, mul_inv_cancel_left] at h'; exact h'.symm
  have hfix : autVertexAct M (y ^ ((m₂ : ℤ) - m₁)) (M.vertexOf (M.edgeRev d₀)) =
      M.vertexOf (M.edgeRev d₀) := by
    have hz0 : autVertexAct M z (M.vertexOf d₀) = M.vertexOf (M.edgeRev d₀) := by
      rw [autVertexAct_vertexOf, RibbonGraph.edgeInv_dart_apply]
    rw [autVertexAct_mul, autVertexAct_mul, hz0] at hv_eq
    have h := congrArg (autVertexAct M (y ^ m₁)⁻¹) hv_eq
    rw [← autVertexAct_mul, inv_mul_cancel, autVertexAct_one] at h
    have hcomm : y ^ ((m₂ : ℤ) - m₁) = (y ^ m₁)⁻¹ * y ^ m₂ := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← zpow_natCast y m₂, ← zpow_natCast y m₁,
        ← zpow_neg, ← zpow_add, add_comm, zpow_add]
    rw [hcomm, autVertexAct_mul, ← h]
  have hker_mem : y ^ ((m₂ : ℤ) - m₁) ∈ Subgroup.zpowers (y ^ (r - 1)) := by
    rw [zpowers_vertexGen_pow_eq_ker_autVertexActHom hM d₀]
    exact mem_ker_of_zpowers_fix_edgeRev hM d₀ (Subgroup.zpow_mem_zpowers y _) hfix
  exact (eq_of_dvd_sub_lt hm₂ hm₁
    (dvd_of_zpow_mem_zpowers_pow (orderOf_vertexGen_eq_of_completeMultigraph hM d₀) hker_mem)).symm

/-- Quotienting `M.Aut` by `N = ⟨y^{r-1}⟩` gives an orientably-regular embedding of `K_r`. -/
theorem quotientMap_isOrientablyRegularCompleteMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (d₀ : M.D)
    [hN : (Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1))).Normal]
    [Fintype (M.Aut ⧸ Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1)))]
    [DecidableEq (M.Aut ⧸ Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1)))] :
    IsOrientablyRegularCompleteMultigraph
      (RibbonGraph.cayleyMap
        (QuotientGroup.mk (s := Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1)))
          (M.vertexGen hM.1 d₀))
        (QuotientGroup.mk (s := Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (r - 1)))
          (M.edgeInv hM.1 d₀))
        (by rw [ne_eq, QuotientGroup.eq_one_iff]; exact edgeInv_notMem_zpowers_vertexGen_pow hM d₀)
        (by rw [← QuotientGroup.mk_pow, M.edgeInv_sq, QuotientGroup.mk_one]))
      r 1 :=
  quotientHom_isOrientablyRegularCompleteMultigraph hM d₀ (QuotientGroup.mk' _)
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) _ _

/-- **Converse lift criterion (general homomorphism form)**: if `π : G →* Q` has kernel
`N = ⟨y^{r-1}⟩` and induces an orientably-regular embedding of `K_r`, then `cayleyMap y z` is an
orientably-regular embedding of `K_r^{(t)}`. -/
theorem isOrientablyRegularCompleteMultigraph_cayleyMap_of_quotientHom {G Q : Type u}
    [Group G] [Fintype G] [DecidableEq G] [Group Q] [Fintype Q] [DecidableEq Q]
    {y z : G} (hz_ne : z ≠ 1) (hz_sq : z ^ 2 = 1) (hgen : Subgroup.closure {y, z} = ⊤)
    {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hcard : Nat.card G = r * (r - 1) * t) (hord : orderOf y = (r - 1) * t)
    (π : G →* Q) (hker : π.ker = Subgroup.zpowers (y ^ (r - 1)))
    (hπz_ne : π z ≠ 1) (hπz_sq : π z ^ 2 = 1)
    (hQ : IsOrientablyRegularCompleteMultigraph (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq)
      r 1) :
    IsOrientablyRegularCompleteMultigraph (RibbonGraph.cayleyMap y z hz_ne hz_sq) r t := by
  have hN : (Subgroup.zpowers (y ^ (r - 1))).Normal := hker ▸ MonoidHom.normal_ker π
  have hsimp := (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).isSimple_iff.mp hQ.2.isSimple
  refine isOrientablyRegularCompleteMultigraph_cayleyMap_of_cosets hz_ne hz_sq hgen hr ht hcard
    hord hN ?_ ?_
  · intro hmem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hloop : (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf (1 : Q) =
        (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf
          ((RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).edgeRev (1 : Q)) := by
      change (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf (1 : Q) =
        (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf ((1 : Q) * π z)
      rw [vertexOf_cayleyMap_eq_iff, inv_one, one_mul, one_mul]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [← map_zpow, hk]⟩
    exact hQ.2.2.1 (1 : Q) hloop
  · intro m₁ m₂ hm₁ hm₂ hmem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hsrc : (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf ((π y) ^ m₁) =
        (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf ((π y) ^ m₂) := by
      rw [vertexOf_cayleyMap_eq_iff]
      exact Subgroup.mem_zpowers_iff.mpr ⟨(m₂ : ℤ) - m₁,
        by rw [zpow_sub, zpow_natCast, zpow_natCast]; group⟩
    have htgt : (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf
          ((RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).edgeRev ((π y) ^ m₁)) =
        (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf
          ((RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).edgeRev ((π y) ^ m₂)) := by
      change (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf ((π y) ^ m₁ * π z) =
        (RibbonGraph.cayleyMap (π y) (π z) hπz_ne hπz_sq).vertexOf ((π y) ^ m₂ * π z)
      rw [vertexOf_cayleyMap_eq_iff]
      exact Subgroup.mem_zpowers_iff.mpr
        ⟨k, by rw [← map_zpow, hk]; simp [map_mul, map_inv, map_pow]⟩
    have heqQ : (π y) ^ m₁ = (π y) ^ m₂ := hsimp.2 _ _ hsrc htgt
    have hker_mem : y ^ ((m₁ : ℤ) - m₂) ∈ Subgroup.zpowers (y ^ (r - 1)) := by
      rw [← hker, MonoidHom.mem_ker, zpow_sub, zpow_natCast, zpow_natCast, map_mul, map_inv,
        map_pow, map_pow, heqQ, mul_inv_cancel]
    exact eq_of_dvd_sub_lt hm₁ hm₂ (dvd_of_zpow_mem_zpowers_pow hord hker_mem)

/-- **Converse lift criterion (quotient-group form)**: if `N = ⟨y^{r-1}⟩` is normal in `G` and
the quotient Cayley map on `G ⧸ N` is an orientably-regular embedding of `K_r`, then
`cayleyMap y z` is an orientably-regular embedding of `K_r^{(t)}`. -/
theorem isOrientablyRegularCompleteMultigraph_cayleyMap {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] {y z : G} (hz_ne : z ≠ 1) (hz_sq : z ^ 2 = 1)
    (hgen : Subgroup.closure {y, z} = ⊤) {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hcard : Nat.card G = r * (r - 1) * t) (hord : orderOf y = (r - 1) * t)
    [hN : (Subgroup.zpowers (y ^ (r - 1))).Normal]
    [Fintype (G ⧸ Subgroup.zpowers (y ^ (r - 1)))]
    [DecidableEq (G ⧸ Subgroup.zpowers (y ^ (r - 1)))]
    (hmkz_ne : (QuotientGroup.mk z : G ⧸ Subgroup.zpowers (y ^ (r - 1))) ≠ 1)
    (hQ : IsOrientablyRegularCompleteMultigraph
      (RibbonGraph.cayleyMap
        (QuotientGroup.mk (s := Subgroup.zpowers (y ^ (r - 1))) y)
        (QuotientGroup.mk (s := Subgroup.zpowers (y ^ (r - 1))) z)
        hmkz_ne (by rw [← QuotientGroup.mk_pow, hz_sq, QuotientGroup.mk_one])) r 1) :
    IsOrientablyRegularCompleteMultigraph (RibbonGraph.cayleyMap y z hz_ne hz_sq) r t :=
  isOrientablyRegularCompleteMultigraph_cayleyMap_of_quotientHom hz_ne hz_sq hgen hr ht hcard hord
    (QuotientGroup.mk' _) (QuotientGroup.ker_mk' _) hmkz_ne _ hQ

end QuotientAndLift

/-! ### 5. Wilson Operator (`rotPower`) Properties and Orbits -/

section WilsonOperator

private theorem exists_coprime_mul_mod_eq_one {j n : ℕ} (hn : 0 < n) (hj : Nat.Coprime j n) :
    ∃ k : ℕ, Nat.Coprime k n ∧ (j * k) % n = 1 % n := by
  have hbez : (1 : ℤ) = (j : ℤ) * Nat.gcdA j n + (n : ℤ) * Nat.gcdB j n := by
    simpa [hj.gcd_eq_one] using Nat.gcd_eq_gcd_ab j n
  have hnZ : (0 : ℤ) < n := by positivity
  let k : ℕ := (Nat.gcdA j n % (n : ℤ)).toNat
  have hkZ : (k : ℤ) = Nat.gcdA j n % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hnZ.ne')
  have hmodZ : ((j * k : ℕ) : ℤ) % (n : ℤ) = (1 : ℤ) % (n : ℤ) := by
    rw [Nat.cast_mul, hkZ, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (j : ℤ) * Nat.gcdA j n = 1 + (n : ℤ) * (-Nat.gcdB j n) := by
      have : (n : ℤ) * (-Nat.gcdB j n) = -((n : ℤ) * Nat.gcdB j n) := by ring
      omega
    rw [h1, Int.add_mul_emod_self_left]
  have hmod : (j * k) % n = 1 % n := Int.ofNat.inj (by simpa [Int.natCast_emod] using hmodZ)
  refine ⟨k, ?_, hmod⟩
  rw [Nat.Coprime, ← Nat.dvd_one]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [← Nat.mod_eq_of_lt (show 1 < n by omega), ← hmod]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right k n)).mpr
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left k n) j)

private theorem zpowers_pow_eq_of_coprime {G : Type*} [Group G] [Finite G] (g : G) {j : ℕ}
    (hj : Nat.Coprime j (orderOf g)) : Subgroup.zpowers (g ^ j) = Subgroup.zpowers g := by
  obtain ⟨k, _, hjk⟩ := exists_coprime_mul_mod_eq_one (orderOf_pos g) hj
  refine le_antisymm (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers g) j))
    (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), ?_⟩))
  rw [zpow_natCast, ← pow_mul, ← pow_mod_orderOf, hjk, pow_mod_orderOf, pow_one]

/-- The `j`-th rotational power of a regular map `M` is isomorphic to `cayleyMap (y ^ j) z`. -/
noncomputable def rotPower_iso_cayleyMap {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D)
    (j : ℕ) [DecidableEq M.Aut] :
    (rotPower M j).Iso (RibbonGraph.cayleyMap (M.vertexGen hM d₀ ^ j) (M.edgeInv hM d₀)
      (M.edgeInv_ne_one hM d₀) (M.edgeInv_sq hM d₀)) :=
  (isoRotPower (isoCayleyMap hM d₀) j).trans
    { dart := Equiv.refl M.Aut
      map_rot := fun g ↦ DFunLike.congr_fun (mulRight_pow (M.vertexGen hM d₀) j) g
      map_edgeRev := fun _ ↦ rfl }

/-- A rotational power with exponent coprime to `orderOf (vertexGen)` preserves regularity. -/
theorem isRegular_rotPower {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D) {j : ℕ}
    (hj : Nat.Coprime j (orderOf (M.vertexGen hM d₀))) : (rotPower M j).IsRegular := by
  classical
  rw [(rotPower_iso_cayleyMap hM d₀ j).isRegular_iff]
  refine RibbonGraph.isRegular_cayleyMap _ _ _ _ ?_
  rw [eq_top_iff, ← M.closure_vertexGen_edgeInv_eq_top hM d₀, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · have hmem : M.vertexGen hM d₀ ∈ Subgroup.zpowers (M.vertexGen hM d₀ ^ j) := by
      rw [zpowers_pow_eq_of_coprime _ hj]; exact Subgroup.mem_zpowers _
    exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) hmem
  · exact Subgroup.subset_closure (by simp)

/-- Taking a `j`-th rotational power with `Nat.Coprime j ((r - 1) * t)` preserves orientably-regular
embeddings of `K_r^{(t)}`. -/
theorem isOrientablyRegularCompleteMultigraph_rotPower {M : RibbonGraph.{u}} {r t j : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (hj : Nat.Coprime j ((r - 1) * t)) :
    IsOrientablyRegularCompleteMultigraph (rotPower M j) r t := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  have hord_y := orderOf_vertexGen_eq_of_completeMultigraph hM d₀
  have hord_rot : orderOf M.rot = (r - 1) * t :=
    (orderOf_rot_eq_orderOf_vertexGen hM.1 d₀).trans hord_y
  have hzp := zpowers_pow_eq_of_coprime M.rot (hord_rot.symm ▸ hj)
  have hsc : ∀ a b : M.D, (M.rot ^ j).SameCycle a b ↔ M.rot.SameCycle a b := fun a b ↦ by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hzp ▸ Subgroup.zpow_mem_zpowers (M.rot ^ j) k)
      exact ⟨m, (congrFun (congrArg DFunLike.coe hm) a).trans hk⟩
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hzp.symm ▸ Subgroup.zpow_mem_zpowers M.rot k)
      exact ⟨m, (congrFun (congrArg DFunLike.coe hm) a).trans hk⟩
  let vEquiv : (rotPower M j).Vertex ≃ M.Vertex := Quotient.congr (Equiv.refl M.D) hsc
  refine ⟨isRegular_rotPower hM.1 d₀ (hord_y.symm ▸ hj), (Fintype.card_congr vEquiv).trans hM.2.1,
    fun d h ↦ ?_, fun u v huv ↦ ?_⟩
  · let d' : M.D := d
    exact hM.2.2.1 d' (congrArg vEquiv h)
  · rw [← hM.2.2.2 (vEquiv u) (vEquiv v) (vEquiv.injective.ne huv)]
    refine Finset.card_bij (fun (d : (rotPower M j).D) _ ↦ (d : M.D)) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro d hd
      rw [Finset.mem_filter] at hd
      let d' : M.D := d
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ d', congrArg vEquiv hd.2.1, congrArg vEquiv hd.2.2⟩
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, vEquiv.injective hd.2.1,
        vEquiv.injective hd.2.2⟩, rfl⟩

/-- For an orientably-regular `K_r^{(t)}` embedding, `rotPower M j` depends on `j` only modulo
`(r - 1) * t`. -/
theorem rotPower_mod_completeMultigraph {M : RibbonGraph.{u}} {r t : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r t) (j : ℕ) :
    rotPower M (j % ((r - 1) * t)) = rotPower M j := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  have hord : orderOf M.rot = (r - 1) * t :=
    (orderOf_rot_eq_orderOf_vertexGen hM.1 d₀).trans
      (orderOf_vertexGen_eq_of_completeMultigraph hM d₀)
  rw [← hord, rotPower_mod_orderOf]

/-- Two isomorphism classes of orientably-regular `K_r^{(t)}` embeddings lie in the same Wilson
orbit iff one is isomorphic to a coprime rotational power of the other. -/
@[expose] def wilsonOrbitRel (r t : ℕ) :
    CompleteMultigraphMapClass r t → CompleteMultigraphMapClass r t → Prop :=
  Quotient.lift₂
    (fun M N ↦ ∃ j : ℕ, Nat.Coprime j ((r - 1) * t) ∧ Nonempty ((rotPower M.1 j).Iso N.1))
    fun _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ↦ propext
      ⟨fun ⟨j, hj, ⟨g⟩⟩ ↦ ⟨j, hj, ⟨((isoRotPower f₁.symm j).trans g).trans f₂⟩⟩,
       fun ⟨j, hj, ⟨g⟩⟩ ↦ ⟨j, hj, ⟨((isoRotPower f₁ j).trans g).trans f₂.symm⟩⟩⟩

/-- Unfolding `wilsonOrbitRel` on representatives. -/
@[simp] theorem wilsonOrbitRel_mk_iff {r t : ℕ}
    (M N : { M : RibbonGraph.{0} // IsOrientablyRegularCompleteMultigraph M r t }) :
    wilsonOrbitRel r t (Quotient.mk (CompleteMapSetoid r t) M)
        (Quotient.mk (CompleteMapSetoid r t) N) ↔
      ∃ j : ℕ, Nat.Coprime j ((r - 1) * t) ∧ Nonempty ((rotPower M.1 j).Iso N.1) :=
  Iff.rfl

/-- `wilsonOrbitRel r t` is an equivalence relation on `CompleteMultigraphMapClass r t`. -/
theorem equivalence_wilsonOrbitRel (r t : ℕ) : Equivalence (wilsonOrbitRel r t) where
  refl x := Quotient.inductionOn x fun M ↦ ⟨1, Nat.coprime_one_left _, ⟨by rw [rotPower_one]⟩⟩
  symm {x y} := Quotient.inductionOn₂ x y fun M N ⟨j, hj, ⟨g⟩⟩ ↦ by
    obtain ⟨d₀⟩ := (M.1.isConnected_iff.mp M.2.1.isConnected).1
    obtain ⟨hr, ht⟩ := params_bounds_of_dart M.2.2 d₀
    obtain ⟨k, hk, hjk⟩ := exists_coprime_mul_mod_eq_one (Nat.mul_pos (by omega) ht) hj
    refine ⟨k, hk, ⟨(isoRotPower g.symm k).trans ?_⟩⟩
    rw [rotPower_mul, ← rotPower_mod_completeMultigraph M.2 (j * k), hjk,
      rotPower_mod_completeMultigraph M.2 1, rotPower_one]
  trans {x y z} := Quotient.inductionOn₃ x y z fun M N P ⟨j₁, hj₁, ⟨g₁⟩⟩ ⟨j₂, hj₂, ⟨g₂⟩⟩ ↦
    ⟨j₁ * j₂, hj₁.mul_left hj₂,
      ⟨by rw [← rotPower_mul]; exact (isoRotPower g₁ j₂).trans g₂⟩⟩

/-- The setoid of Wilson orbits on `CompleteMultigraphMapClass r t`. -/
@[expose] def wilsonOrbitSetoid (r t : ℕ) : Setoid (CompleteMultigraphMapClass r t) where
  r := wilsonOrbitRel r t
  iseqv := equivalence_wilsonOrbitRel r t

end WilsonOperator

end Papers.arxiv_2311_09666
