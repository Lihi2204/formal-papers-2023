module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.PreLie.MatsushimaNijenhuis
public import Papers.arxiv_2302_07178.CompatiblePreLie

/-!
# Horizontal Lifts, Bidegree Calculus, and Maurer--Cartan Characterizations

This module formalizes the first part of Section 4.1 of Liu and Chen (`arXiv:2302.07178`):

1. **Horizontal lifts**: `liftCochainToV`, `liftRepBilin`, `liftHorizBaseFst`,
   `liftHorizBaseSnd`, `liftHorizFiberFst`, and `liftHorizFiberSnd` on
   `PreLie.PreLieCochain R (g × V) (g × V) p`.
2. **Bidegree calculus**: `IsPureTuple`, `pureCountG`, `pureCountV`, `HasBidegree`,
   `HasBidegree.zero`, `HasBidegree.add`, `HasBidegree.smul`, `HasBidegree.domCongr`,
   `hasBidegree_liftCochainToV`, `hasBidegree_liftRepBilin`, `hasBidegree_liftHorizBaseFst`,
   `hasBidegree_liftHorizBaseSnd`, `hasBidegree_liftHorizFiberFst`,
   `hasBidegree_liftHorizFiberSnd`, and Lemma `\ref{bidegree-1}` (`HasBidegree.mnBracket`).
   The corresponding bidegree submodules and structural isomorphisms live in `Bidegree.lean`.
3. **Maurer--Cartan characterizations**: Proposition `\ref{MC-prelierep}`
   (`IsLeftSymmetricRep.mnCircle_semidirect_eq_zero`,
   `IsLeftSymmetricRep.mnBracket_semidirect_eq_zero`) and Proposition `\ref{pro:MC}`
   (`IsCompatiblePreLieRep.mnBracket_semidirect_eq_zero`,
   `IsCompatiblePreLieRep.bidiffMaurerCartan_semidirect`).

## Main declarations

- `Papers.arxiv_2302_07178.liftCochainToV`,
  `Papers.arxiv_2302_07178.liftRepBilin`,
  `Papers.arxiv_2302_07178.liftHorizBaseFst`,
  `Papers.arxiv_2302_07178.liftHorizBaseSnd`,
  `Papers.arxiv_2302_07178.liftHorizFiberFst`,
  `Papers.arxiv_2302_07178.liftHorizFiberSnd`.
- `Papers.arxiv_2302_07178.HasBidegree`,
  `Papers.arxiv_2302_07178.HasBidegree.mnBracket`.
- `Papers.arxiv_2302_07178.IsLeftSymmetricRep.mnCircle_semidirect_eq_zero`,
  `Papers.arxiv_2302_07178.IsLeftSymmetricRep.mnBracket_semidirect_eq_zero`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLieRep.mnBracket_semidirect_eq_zero`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLieRep.bidiffMaurerCartan_semidirect`.

## Source correspondence

- `main.tex`, Section 4.1 (`lines 809–911`):
  - Horizontal lifts and bidegree: `liftCochainToV`, `liftRepBilin`, `liftHorizBaseFst`,
    `liftHorizBaseSnd`, `liftHorizFiberFst`, `liftHorizFiberSnd`, `HasBidegree`.
  - Lemma `\ref{bidegree-1}`: `HasBidegree.mnBracket`.
  - Proposition `\ref{MC-prelierep}`: `IsLeftSymmetricRep.mnCircle_semidirect_eq_zero`,
    `IsLeftSymmetricRep.mnBracket_semidirect_eq_zero`.
  - Proposition `\ref{pro:MC}`: `IsCompatiblePreLieRep.mnBracket_semidirect_eq_zero`,
    `IsCompatiblePreLieRep.bidiffMaurerCartan_semidirect`.
-/

public section

namespace Papers.arxiv_2302_07178

/-! ### 1. Horizontal Lifts and Bidegree on `g × V` -/

section HorizontalLiftAndBidegree
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup V] [Module R V]

private def postLiftToV : (g →ₗ[R] V) →ₗ[R] ((g × V) →ₗ[R] (g × V)) where
  toFun φ := (LinearMap.inr R g V).comp (φ.comp (LinearMap.fst R g V))
  map_add' _ _ := by ext p <;> simp
  map_smul' _ _ := by ext p <;> simp

/-- Horizontal lift of a `V`-valued pre-Lie `p`-cochain on `g` to a `(g × V)`-valued pre-Lie
`p`-cochain on `g × V`, given by `ĉ((x₁, v₁), ..., (xₚ, vₚ), (z, w)) = (0, c(x₁, ..., xₚ, z))`. -/
def liftCochainToV {p : ℕ} :
    PreLie.PreLieCochain R g V p →ₗ[R] PreLie.PreLieCochain R (g × V) (g × V) p where
  toFun c := ⟨(postLiftToV.compAlternatingMap c.toAlt).compLinearMap (LinearMap.fst R g V)⟩
  map_add' c₁ c₂ := by
    ext xs z <;> simp [postLiftToV, LinearMap.compAlternatingMap_apply]
  map_smul' r c := by
    ext xs z <;> simp [postLiftToV, LinearMap.compAlternatingMap_apply]

/-- Pointwise evaluation of `liftCochainToV`. -/
@[simp, grind =]
theorem liftCochainToV_apply {p : ℕ} (c : PreLie.PreLieCochain R g V p)
    (xs : Fin p → g × V) (z : g × V) :
    (liftCochainToV c).apply xs z = (0, c.apply (fun i ↦ (xs i).1) z.1) := by
  simp [liftCochainToV, postLiftToV, LinearMap.compAlternatingMap_apply,
    PreLie.PreLieCochain.apply_def]

/-- Horizontal lift `π + ρ + μ` of a bilinear multiplication `mul` and a pair of operator
families `(ρ, μ)` to `PreLie.PreLieCochain R (g × V) (g × V) 1`. -/
def liftRepBilin (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V) :
    PreLie.PreLieCochain R (g × V) (g × V) 1 :=
  PreLie.PreLieCochain.ofBilin (LinearMap.preLieSemidirectBilin mul ρ μ)

/-- Pointwise evaluation of `liftRepBilin`. -/
@[simp, grind =]
theorem liftRepBilin_apply (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V)
    (xs : Fin 1 → g × V) (z : g × V) :
    (liftRepBilin mul ρ μ).apply xs z =
      (mul (xs 0).1 z.1, ρ (xs 0).1 z.2 + μ z.1 (xs 0).2) := by
  simp [liftRepBilin]

private def liftHorizGen {U W : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] {a b : ℕ} (proj : (g × V) →ₗ[R] U)
    (post : W →ₗ[R] (g × V))
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (U →ₗ[R] W))) :
    PreLie.PreLieCochain R (g × V) (g × V) (a + b) :=
  let M := (V [⋀^Fin b]→ₗ[R] (U →ₗ[R] W)) →ₗ[R] W
  let H := (g × V) × M × W
  let toG : H →ₗ[R] g := (LinearMap.fst R g V).comp (LinearMap.fst R (g × V) (M × W))
  let toV : H →ₗ[R] V := (LinearMap.snd R g V).comp (LinearMap.fst R (g × V) (M × W))
  let postP : (V [⋀^Fin b]→ₗ[R] (U →ₗ[R] W)) →ₗ[R] (H →ₗ[R] H) :=
    { toFun := fun φ ↦
        { toFun := fun h ↦ ((0 : g × V), (0 : M), h.2.1 φ)
          map_add' := fun h₁ h₂ ↦ by dsimp only [H, M]; ext <;> simp
          map_smul' := fun r h ↦ by dsimp only [H, M]; ext <;> simp }
      map_add' := fun φ₁ φ₂ ↦ by dsimp only [H, M]; ext h <;> simp
      map_smul' := fun r φ ↦ by dsimp only [H, M]; ext h <;> simp }
  let P : PreLie.PreLieCochain R H H a := ⟨(postP.compAlternatingMap f).compLinearMap toG⟩
  let evalV : V [⋀^Fin b]→ₗ[R] ((V [⋀^Fin b]→ₗ[R] (U →ₗ[R] W)) →ₗ[R] (U →ₗ[R] W)) :=
    { toFun := fun vs ↦
        { toFun := fun φ ↦ φ vs
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_update_add' := fun vs idx u v ↦ by ext φ; simp
      map_update_smul' := fun vs idx c u ↦ by ext φ; simp
      map_eq_zero_of_eq' := fun vs i j hv hij ↦ by ext φ; simp [φ.map_eq_zero_of_eq vs hv hij] }
  let postQ : ((V [⋀^Fin b]→ₗ[R] (U →ₗ[R] W)) →ₗ[R] (U →ₗ[R] W)) →ₗ[R] (H →ₗ[R] H) :=
    { toFun := fun ev ↦
        { toFun := fun h ↦
            ((0 : g × V), ({ toFun := fun φ ↦ ev φ (proj h.1)
                             map_add' := fun _ _ ↦ by simp
                             map_smul' := fun _ _ ↦ by simp } : M), (0 : W))
          map_add' := fun h₁ h₂ ↦ by dsimp only [H, M]; ext <;> simp
          map_smul' := fun r h ↦ by dsimp only [H, M]; ext <;> simp }
      map_add' := fun ev₁ ev₂ ↦ by dsimp only [H, M]; ext h <;> simp
      map_smul' := fun r ev ↦ by dsimp only [H, M]; ext h <;> simp }
  let Q : PreLie.PreLieCochain R H H b := ⟨(postQ.compAlternatingMap evalV).compLinearMap toV⟩
  let emb : (g × V) →ₗ[R] H := LinearMap.inl R (g × V) (M × W)
  let out : H →ₗ[R] (g × V) :=
    post.comp ((LinearMap.snd R M W).comp (LinearMap.snd R (g × V) (M × W)))
  let outLin : (H →ₗ[R] H) →ₗ[R] ((g × V) →ₗ[R] (g × V)) :=
    { toFun := fun φ ↦ out.comp (φ.comp emb)
      map_add' := fun _ _ ↦ by dsimp only [H, M]; ext p <;> simp
      map_smul' := fun _ _ ↦ by dsimp only [H, M]; ext p <;> simp }
  ⟨(outLin.compAlternatingMap (PreLie.mnCircle2 P Q).toAlt).compLinearMap emb⟩

private theorem liftHorizGen_apply {U W : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] {a b : ℕ} (proj : (g × V) →ₗ[R] U)
    (post : W →ₗ[R] (g × V))
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (U →ₗ[R] W)))
    (ys : Fin (a + b) → g × V) (z : g × V) :
    (liftHorizGen proj post f).apply ys z =
      ∑ σ ∈ PreLie.unshuffle2Finset a b,
        Equiv.Perm.sign σ •
          post (f (fun i ↦ (ys (σ (Fin.castAdd b i))).1)
            (fun j ↦ (ys (σ (Fin.natAdd a j))).2) (proj z)) := by
  simp only [liftHorizGen, PreLie.PreLieCochain.apply_mk, AlternatingMap.compLinearMap_apply,
    LinearMap.compAlternatingMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.snd_apply, LinearMap.fst_apply,
    PreLie.mnCircle2_apply, ← PreLie.PreLieCochain.apply_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Prod.smul_snd, Units.smul_def, map_zsmul]
  rfl

/-- Horizontal lift of `f : ∧^{k-1} g ⊗ ∧^l V ⊗ g → g` (with `a = k - 1`) to
`PreLie.PreLieCochain R (g × V) (g × V) (a + l)`. -/
def liftHorizBaseFst {a l : ℕ}
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin l]→ₗ[R] (g →ₗ[R] g))) :
    PreLie.PreLieCochain R (g × V) (g × V) (a + l) :=
  liftHorizGen (LinearMap.fst R g V) (LinearMap.inl R g V) f

/-- Pointwise evaluation of `liftHorizBaseFst`. -/
@[simp, grind =]
theorem liftHorizBaseFst_apply {a l : ℕ}
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin l]→ₗ[R] (g →ₗ[R] g)))
    (ys : Fin (a + l) → g × V) (z : g × V) :
    (liftHorizBaseFst f).apply ys z =
      ∑ σ ∈ PreLie.unshuffle2Finset a l,
        Equiv.Perm.sign σ •
          (f (fun i ↦ (ys (σ (Fin.castAdd l i))).1)
            (fun j ↦ (ys (σ (Fin.natAdd a j))).2) z.1, (0 : V)) :=
  liftHorizGen_apply _ _ f ys z

/-- Horizontal lift of `f : ∧^{k-1} g ⊗ ∧^l V ⊗ g → V` (with `a = k - 1`) to
`PreLie.PreLieCochain R (g × V) (g × V) (a + l)`. -/
def liftHorizBaseSnd {a l : ℕ}
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin l]→ₗ[R] (g →ₗ[R] V))) :
    PreLie.PreLieCochain R (g × V) (g × V) (a + l) :=
  liftHorizGen (LinearMap.fst R g V) (LinearMap.inr R g V) f

/-- Pointwise evaluation of `liftHorizBaseSnd`. -/
@[simp, grind =]
theorem liftHorizBaseSnd_apply {a l : ℕ}
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin l]→ₗ[R] (g →ₗ[R] V)))
    (ys : Fin (a + l) → g × V) (z : g × V) :
    (liftHorizBaseSnd f).apply ys z =
      ∑ σ ∈ PreLie.unshuffle2Finset a l,
        Equiv.Perm.sign σ •
          ((0 : g), f (fun i ↦ (ys (σ (Fin.castAdd l i))).1)
            (fun j ↦ (ys (σ (Fin.natAdd a j))).2) z.1) :=
  liftHorizGen_apply _ _ f ys z

/-- Horizontal lift of `f : ∧^k g ⊗ ∧^{l-1} V ⊗ V → g` (with `b = l - 1`) to
`PreLie.PreLieCochain R (g × V) (g × V) (k + b)`. -/
def liftHorizFiberFst {k b : ℕ}
    (f : g [⋀^Fin k]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (V →ₗ[R] g))) :
    PreLie.PreLieCochain R (g × V) (g × V) (k + b) :=
  liftHorizGen (LinearMap.snd R g V) (LinearMap.inl R g V) f

/-- Pointwise evaluation of `liftHorizFiberFst`. -/
@[simp, grind =]
theorem liftHorizFiberFst_apply {k b : ℕ}
    (f : g [⋀^Fin k]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (V →ₗ[R] g)))
    (ys : Fin (k + b) → g × V) (z : g × V) :
    (liftHorizFiberFst f).apply ys z =
      ∑ σ ∈ PreLie.unshuffle2Finset k b,
        Equiv.Perm.sign σ •
          (f (fun i ↦ (ys (σ (Fin.castAdd b i))).1)
            (fun j ↦ (ys (σ (Fin.natAdd k j))).2) z.2, (0 : V)) :=
  liftHorizGen_apply _ _ f ys z

/-- Horizontal lift of `f : ∧^k g ⊗ ∧^{l-1} V ⊗ V → V` (with `b = l - 1`) to
`PreLie.PreLieCochain R (g × V) (g × V) (k + b)`. -/
def liftHorizFiberSnd {k b : ℕ}
    (f : g [⋀^Fin k]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (V →ₗ[R] V))) :
    PreLie.PreLieCochain R (g × V) (g × V) (k + b) :=
  liftHorizGen (LinearMap.snd R g V) (LinearMap.inr R g V) f

/-- Pointwise evaluation of `liftHorizFiberSnd`. -/
@[simp, grind =]
theorem liftHorizFiberSnd_apply {k b : ℕ}
    (f : g [⋀^Fin k]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (V →ₗ[R] V)))
    (ys : Fin (k + b) → g × V) (z : g × V) :
    (liftHorizFiberSnd f).apply ys z =
      ∑ σ ∈ PreLie.unshuffle2Finset k b,
        Equiv.Perm.sign σ •
          ((0 : g), f (fun i ↦ (ys (σ (Fin.castAdd b i))).1)
            (fun j ↦ (ys (σ (Fin.natAdd k j))).2) z.2) :=
  liftHorizGen_apply _ _ f ys z

/-- A tuple `(ys, z)` in `(g × V)^p × (g × V)` is pure with type mask `(isV, zIsV)` if each
coordinate with `isV i = false` lies in `g × {0}` and each coordinate with `isV i = true` lies in
`{0} × V`, and similarly for `z` according to `zIsV`. -/
def IsPureTuple {p : ℕ} (isV : Fin p → Bool) (zIsV : Bool)
    (ys : Fin p → g × V) (z : g × V) : Prop :=
  (∀ i : Fin p, if isV i then (ys i).1 = 0 else (ys i).2 = 0) ∧
    (if zIsV then z.1 = 0 else z.2 = 0)

/-- Characterization of `IsPureTuple`. -/
@[simp, grind =]
theorem isPureTuple_iff {p : ℕ} {isV : Fin p → Bool} {zIsV : Bool}
    {ys : Fin p → g × V} {z : g × V} :
    IsPureTuple isV zIsV ys z ↔
      (∀ i : Fin p, if isV i then (ys i).1 = 0 else (ys i).2 = 0) ∧
        (if zIsV then z.1 = 0 else z.2 = 0) := by
  rw [IsPureTuple]

/-- Number of `g`-type inputs in a pure tuple mask `(isV, zIsV)`. -/
def pureCountG {p : ℕ} (isV : Fin p → Bool) (zIsV : Bool) : ℤ :=
  ((Finset.univ.filter fun i : Fin p ↦ !isV i).card : ℤ) + if zIsV then 0 else 1

/-- Number of `V`-type inputs in a pure tuple mask `(isV, zIsV)`. -/
def pureCountV {p : ℕ} (isV : Fin p → Bool) (zIsV : Bool) : ℤ :=
  ((Finset.univ.filter fun i : Fin p ↦ isV i).card : ℤ) + if zIsV then 1 else 0

/-- Definitional unfolding of `pureCountG`. -/
theorem pureCountG_def {p : ℕ} (isV : Fin p → Bool) (zIsV : Bool) :
    pureCountG isV zIsV =
      ((Finset.univ.filter fun i : Fin p ↦ !isV i).card : ℤ) + if zIsV then 0 else 1 := by
  rw [pureCountG]

/-- Definitional unfolding of `pureCountV`. -/
theorem pureCountV_def {p : ℕ} (isV : Fin p → Bool) (zIsV : Bool) :
    pureCountV isV zIsV =
      ((Finset.univ.filter fun i : Fin p ↦ isV i).card : ℤ) + if zIsV then 1 else 0 := by
  rw [pureCountV]

/-- Total pure-input count across `g` and `V` equals `p + 1`. -/
theorem pureCountG_add_pureCountV {p : ℕ} (isV : Fin p → Bool) (zIsV : Bool) :
    pureCountG isV zIsV + pureCountV isV zIsV = (p : ℤ) + 1 := by
  have hcard :
      (Finset.univ.filter fun i : Fin p ↦ !isV i).card +
        (Finset.univ.filter fun i : Fin p ↦ isV i).card = p := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
      (p := fun i : Fin p ↦ isV i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have h1 : (Finset.univ.filter fun i : Fin p ↦ !isV i) =
        Finset.univ.filter (fun i : Fin p ↦ ¬isV i = true) := by ext i; simp
    have h2 : (Finset.univ.filter fun i : Fin p ↦ isV i) =
        Finset.univ.filter (fun i : Fin p ↦ isV i = true) := by ext i; simp
    rw [h1, h2, add_comm]
    exact h
  dsimp only [pureCountG, pureCountV]
  cases zIsV
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

/-- A pre-Lie cochain `f : PreLie.PreLieCochain R (g × V) (g × V) p` has **bidegree** `k | l`
(`k + l = p`) if it maps `𝒢^{k+1, l}` into `g × {0}`, maps `𝒢^{k, l+1}` into `{0} × V`, and
vanishes on all other homogeneous components. -/
def HasBidegree {p : ℕ} (f : PreLie.PreLieCochain R (g × V) (g × V) p) (k l : ℤ) : Prop :=
  k + l = (p : ℤ) ∧
    ∀ (isV : Fin p → Bool) (zIsV : Bool) (ys : Fin p → g × V) (z : g × V),
      IsPureTuple isV zIsV ys z →
        if pureCountG isV zIsV = k + 1 ∧ pureCountV isV zIsV = l then
          (f.apply ys z).2 = 0
        else if pureCountG isV zIsV = k ∧ pureCountV isV zIsV = l + 1 then
          (f.apply ys z).1 = 0
        else
          f.apply ys z = 0

/-- Characterization of `HasBidegree`. -/
@[simp, grind =]
theorem hasBidegree_iff {p : ℕ} {f : PreLie.PreLieCochain R (g × V) (g × V) p} {k l : ℤ} :
    HasBidegree f k l ↔
      k + l = (p : ℤ) ∧
        ∀ (isV : Fin p → Bool) (zIsV : Bool) (ys : Fin p → g × V) (z : g × V),
          IsPureTuple isV zIsV ys z →
            if pureCountG isV zIsV = k + 1 ∧ pureCountV isV zIsV = l then
              (f.apply ys z).2 = 0
            else if pureCountG isV zIsV = k ∧ pureCountV isV zIsV = l + 1 then
              (f.apply ys z).1 = 0
            else
              f.apply ys z = 0 := by
  rw [HasBidegree]

/-- Sum relation `k + l = p` for a cochain of bidegree `k | l`. -/
theorem HasBidegree.add_eq {p : ℕ} {f : PreLie.PreLieCochain R (g × V) (g × V) p}
    {k l : ℤ} (h : HasBidegree f k l) : k + l = (p : ℤ) :=
  (hasBidegree_iff.mp h).1

/-- Homogeneous evaluation property of a cochain of bidegree `k | l` on pure tuples. -/
theorem HasBidegree.apply_pure {p : ℕ} {f : PreLie.PreLieCochain R (g × V) (g × V) p}
    {k l : ℤ} (h : HasBidegree f k l) {isV : Fin p → Bool} {zIsV : Bool}
    {ys : Fin p → g × V} {z : g × V} (hp : IsPureTuple isV zIsV ys z) :
    if pureCountG isV zIsV = k + 1 ∧ pureCountV isV zIsV = l then
      (f.apply ys z).2 = 0
    else if pureCountG isV zIsV = k ∧ pureCountV isV zIsV = l + 1 then
      (f.apply ys z).1 = 0
    else
      f.apply ys z = 0 :=
  (hasBidegree_iff.mp h).2 isV zIsV ys z hp

/-- `liftCochainToV c` has bidegree `(p + 1) | (-1)`. -/
theorem hasBidegree_liftCochainToV {p : ℕ} (c : PreLie.PreLieCochain R g V p) :
    HasBidegree (liftCochainToV c) ((p : ℤ) + 1) (-1) := by
  refine ⟨by omega, fun isV zIsV ys z hpure ↦ ?_⟩
  have hsum := pureCountG_add_pureCountV isV zIsV
  have hVnonneg : 0 ≤ pureCountV isV zIsV := by simp only [pureCountV]; split_ifs <;> omega
  split_ifs with h1 h2
  · omega
  · rfl
  · have hVpos : 1 ≤ pureCountV isV zIsV := by omega
    simp only [pureCountV] at hVpos
    cases hz : zIsV
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.one_le_cast] at hVpos
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hVpos
      rw [Finset.mem_filter] at hi
      have hxi : (ys i).1 = 0 := by have hpi := hpure.1 i; rw [hi.2] at hpi; exact hpi
      ext <;> simp [liftCochainToV_apply, c.map_coord_zero (xs := fun j ↦ (ys j).1) i hxi z.1]
    · have hz1 : z.1 = 0 := by have hpz := hpure.2; rw [hz] at hpz; exact hpz
      ext <;> simp [liftCochainToV_apply, hz1]

/-- `liftRepBilin mul ρ μ` has bidegree `1 | 0`. -/
theorem hasBidegree_liftRepBilin (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V) :
    HasBidegree (liftRepBilin mul ρ μ) 1 0 := by
  refine ⟨rfl, fun isV zIsV ys z hpure ↦ ?_⟩
  have hp0 := hpure.1 0; have hpz := hpure.2
  cases h0 : isV 0 <;> cases hz : zIsV <;>
    simp only [h0, hz, Bool.false_eq_true, ↓reduceIte] at hp0 hpz <;>
    (rw [pureCountG, pureCountV, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_one, Fin.sum_univ_one];
     simp [h0, hp0, hpz])

/-- The zero cochain has every valid bidegree `k | l` with `k + l = p`. -/
theorem HasBidegree.zero {p : ℕ} {k l : ℤ} (hkl : k + l = (p : ℤ)) :
    HasBidegree (0 : PreLie.PreLieCochain R (g × V) (g × V) p) k l :=
  ⟨hkl, fun _ _ _ _ _ ↦ by split_ifs <;> simp⟩

/-- Sum of two cochains of bidegree `k | l` has bidegree `k | l`. -/
theorem HasBidegree.add {p : ℕ} {f₁ f₂ : PreLie.PreLieCochain R (g × V) (g × V) p}
    {k l : ℤ} (h₁ : HasBidegree f₁ k l) (h₂ : HasBidegree f₂ k l) :
    HasBidegree (f₁ + f₂) k l := by
  refine ⟨h₁.1, fun isV zIsV ys z hpure ↦ ?_⟩
  have hf₁ := h₁.2 isV zIsV ys z hpure; have hf₂ := h₂.2 isV zIsV ys z hpure
  split_ifs at hf₁ hf₂ ⊢ <;> simp [hf₁, hf₂]

/-- Scalar multiple of a cochain of bidegree `k | l` has bidegree `k | l`. -/
theorem HasBidegree.smul {p : ℕ} (c : R)
    {f : PreLie.PreLieCochain R (g × V) (g × V) p} {k l : ℤ} (h : HasBidegree f k l) :
    HasBidegree (c • f) k l := by
  refine ⟨h.1, fun isV zIsV ys z hpure ↦ ?_⟩
  have hf := h.2 isV zIsV ys z hpure
  split_ifs at hf ⊢ <;> simp [hf]

private lemma hasBidegree_sub {p : ℕ} {f₁ f₂ : PreLie.PreLieCochain R (g × V) (g × V) p}
    {k l : ℤ} (h₁ : HasBidegree f₁ k l) (h₂ : HasBidegree f₂ k l) :
    HasBidegree (f₁ - f₂) k l := by
  refine ⟨h₁.1, fun isV zIsV ys z hpure ↦ ?_⟩
  have hf₁ := h₁.2 isV zIsV ys z hpure; have hf₂ := h₂.2 isV zIsV ys z hpure
  split_ifs at hf₁ hf₂ ⊢ <;> simp [hf₁, hf₂]

private lemma hasBidegree_zsmul {p : ℕ} (c : ℤ)
    {f : PreLie.PreLieCochain R (g × V) (g × V) p} {k l : ℤ} (h : HasBidegree f k l) :
    HasBidegree (c • f) k l := by
  refine ⟨h.1, fun isV zIsV ys z hpure ↦ ?_⟩
  have hf := h.2 isV zIsV ys z hpure
  split_ifs at hf ⊢ <;> simp [hf]

/-- Transporting a cochain along an arity equality preserves bidegree. -/
theorem HasBidegree.domCongr {p q : ℕ} (hpq : p = q)
    {f : PreLie.PreLieCochain R (g × V) (g × V) p} {k l : ℤ} (h : HasBidegree f k l) :
    HasBidegree (f.domCongr hpq) k l := by subst hpq; exact h

private lemma filter_card_perm_split {a b : ℕ} (isV : Fin (a + b) → Bool)
    (σ : Equiv.Perm (Fin (a + b))) :
    (Finset.univ.filter fun i : Fin (a + b) ↦ isV i).card =
      (Finset.univ.filter fun i : Fin a ↦ isV (σ (Fin.castAdd b i))).card +
        (Finset.univ.filter fun j : Fin b ↦ isV (σ (Fin.natAdd a j))).card := by
  have hperm :
      (Finset.univ.filter fun i : Fin (a + b) ↦ isV i).card =
        (Finset.univ.filter fun i : Fin (a + b) ↦ isV (σ i)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact (Equiv.Perm.sum_comp σ _ (fun i ↦ if isV i then (1 : ℕ) else 0) (by simp)).symm
  rw [hperm, Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]

private lemma filter_neg_card_perm_split {a b : ℕ} (isV : Fin (a + b) → Bool)
    (σ : Equiv.Perm (Fin (a + b))) :
    (Finset.univ.filter fun i : Fin (a + b) ↦ !isV i).card =
      (Finset.univ.filter fun i : Fin a ↦ !isV (σ (Fin.castAdd b i))).card +
        (Finset.univ.filter fun j : Fin b ↦ !isV (σ (Fin.natAdd a j))).card :=
  filter_card_perm_split (fun i ↦ !isV i) σ

private lemma hasBidegree_liftHorizGen {U W : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] {a b : ℕ} (proj : (g × V) →ₗ[R] U)
    (post : W →ₗ[R] (g × V)) (projIsV postIsV : Bool)
    (hproj : ∀ z : g × V, (if !projIsV then z.1 = 0 else z.2 = 0) → proj z = 0)
    (hpost : ∀ w : W, if postIsV then (post w).1 = 0 else (post w).2 = 0)
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (U →ₗ[R] W))) :
    HasBidegree (liftHorizGen proj post f)
      ((a : ℤ) + (if projIsV then 0 else 1) - (if postIsV then 0 else 1))
      ((b : ℤ) + (if projIsV then 1 else 0) - (if postIsV then 1 else 0)) := by
  refine ⟨by cases projIsV <;> cases postIsV <;> simp,
    fun isV zIsV ys z hpure ↦ ?_⟩
  let nG := (Finset.univ.filter fun i : Fin (a + b) ↦ !isV i).card
  let nV := (Finset.univ.filter fun i : Fin (a + b) ↦ isV i).card
  have hsum : nG + nV = a + b := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (a + b))))
      (p := fun i : Fin (a + b) ↦ isV i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have h1 : (Finset.univ.filter fun i : Fin (a + b) ↦ !isV i) =
        Finset.univ.filter (fun i : Fin (a + b) ↦ ¬isV i = true) := by ext i; simp
    have h2 : (Finset.univ.filter fun i : Fin (a + b) ↦ isV i) =
        Finset.univ.filter (fun i : Fin (a + b) ↦ isV i = true) := by ext i; simp
    change (Finset.univ.filter fun i : Fin (a + b) ↦ !isV i).card +
      (Finset.univ.filter fun i : Fin (a + b) ↦ isV i).card = a + b
    rw [h1, h2, add_comm]
    exact h
  have hkill_proj : zIsV ≠ projIsV → (liftHorizGen proj post f).apply ys z = 0 := by
    intro hne
    have hpz := hpure.2
    have hcond : if !projIsV then z.1 = 0 else z.2 = 0 := by
      cases zIsV <;> cases projIsV
      · exact absurd rfl hne
      · exact hpz
      · exact hpz
      · exact absurd rfl hne
    have hz0 : proj z = 0 := hproj z hcond
    rw [liftHorizGen_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [hz0, map_zero, map_zero, smul_zero]
  have hkill_nG : nG ≠ a → (liftHorizGen proj post f).apply ys z = 0 := by
    intro hne
    rw [liftHorizGen_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcard :
          (Finset.univ.filter fun i : Fin a ↦ !isV (σ (Fin.castAdd b i))).card < a := by
        have hs := filter_neg_card_perm_split isV σ
        change nG = _ at hs; omega
      have hex : ∃ i : Fin a, isV (σ (Fin.castAdd b i)) = true := by
        by_contra hall
        have hfull : (Finset.univ.filter fun i : Fin a ↦ !isV (σ (Fin.castAdd b i))) =
            Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr fun h ↦ hall ⟨i, h⟩
        rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      obtain ⟨i, hi⟩ := hex
      have h0 : (ys (σ (Fin.castAdd b i))).1 = 0 := by
        have hpi := hpure.1 (σ (Fin.castAdd b i)); rw [hi] at hpi; exact hpi
      rw [f.map_coord_zero i h0]
      simp
    · have hltV : nV < b := by omega
      have hcard :
          (Finset.univ.filter fun j : Fin b ↦ isV (σ (Fin.natAdd a j))).card < b := by
        have hs := filter_card_perm_split isV σ
        change nV = _ at hs; omega
      have hex : ∃ j : Fin b, isV (σ (Fin.natAdd a j)) = false := by
        by_contra hall
        have hfull : (Finset.univ.filter fun j : Fin b ↦ isV (σ (Fin.natAdd a j))) =
            Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Bool.eq_true_of_not_eq_false fun h ↦ hall ⟨j, h⟩
        rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      obtain ⟨j, hj⟩ := hex
      have h0 : (ys (σ (Fin.natAdd a j))).2 = 0 := by
        have hpi := hpure.1 (σ (Fin.natAdd a j)); rw [hj] at hpi; exact hpi
      rw [(f _).map_coord_zero j h0]
      simp
  have hwant :
      (pureCountG isV zIsV = (a : ℤ) + (if projIsV then 0 else 1) ∧
        pureCountV isV zIsV = (b : ℤ) + (if projIsV then 1 else 0)) ∨
      ((liftHorizGen proj post f).apply ys z = 0) := by
    by_cases hzp : zIsV = projIsV
    · by_cases hn : nG = a
      · left
        have hnV : nV = b := by omega
        simp only [pureCountG, pureCountV, show (Finset.univ.filter fun i ↦ !isV i).card = nG
          from rfl, show (Finset.univ.filter fun i ↦ isV i).card = nV from rfl, hn, hnV, hzp]
        cases projIsV <;> simp
      · right; exact hkill_nG hn
    · right; exact hkill_proj hzp
  rcases hwant with ⟨hG, hV⟩ | hz
  · cases hpostV : postIsV <;> cases hprojV : projIsV <;>
      simp only [hprojV, Bool.false_eq_true, ↓reduceIte] at hG hV ⊢
    · split_ifs with ha hb
      · rw [liftHorizGen_apply, Prod.snd_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hp := hpost (f (fun i ↦ (ys (σ (Fin.castAdd b i))).1)
          (fun j ↦ (ys (σ (Fin.natAdd a j))).2) (proj z))
        simp only [hpostV, Bool.false_eq_true, ↓reduceIte] at hp
        rw [Prod.smul_snd, hp, smul_zero]
      · omega
      · omega
    · split_ifs with ha hb
      · rw [liftHorizGen_apply, Prod.snd_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hp := hpost (f (fun i ↦ (ys (σ (Fin.castAdd b i))).1)
          (fun j ↦ (ys (σ (Fin.natAdd a j))).2) (proj z))
        simp only [hpostV, Bool.false_eq_true, ↓reduceIte] at hp
        rw [Prod.smul_snd, hp, smul_zero]
      · omega
      · omega
    · split_ifs with ha hb
      · omega
      · rw [liftHorizGen_apply, Prod.fst_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hp := hpost (f (fun i ↦ (ys (σ (Fin.castAdd b i))).1)
          (fun j ↦ (ys (σ (Fin.natAdd a j))).2) (proj z))
        simp only [hpostV, ↓reduceIte] at hp
        rw [Prod.smul_fst, hp, smul_zero]
      · omega
    · split_ifs with ha hb
      · omega
      · rw [liftHorizGen_apply, Prod.fst_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hp := hpost (f (fun i ↦ (ys (σ (Fin.castAdd b i))).1)
          (fun j ↦ (ys (σ (Fin.natAdd a j))).2) (proj z))
        simp only [hpostV, ↓reduceIte] at hp
        rw [Prod.smul_fst, hp, smul_zero]
      · omega
  · split_ifs <;> simp [hz]

/-- `liftHorizBaseFst f` has bidegree `a | l`. -/
theorem hasBidegree_liftHorizBaseFst {a l : ℕ}
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin l]→ₗ[R] (g →ₗ[R] g))) :
    HasBidegree (liftHorizBaseFst f) a l := by
  simpa [liftHorizBaseFst] using hasBidegree_liftHorizGen (LinearMap.fst R g V)
    (LinearMap.inl R g V) false false (fun _ h ↦ h) (fun _ ↦ rfl) f

/-- `liftHorizBaseSnd f` has bidegree `(a + 1) | (l - 1)`. -/
theorem hasBidegree_liftHorizBaseSnd {a l : ℕ}
    (f : g [⋀^Fin a]→ₗ[R] (V [⋀^Fin l]→ₗ[R] (g →ₗ[R] V))) :
    HasBidegree (liftHorizBaseSnd f) ((a : ℤ) + 1) ((l : ℤ) - 1) := by
  simpa [liftHorizBaseSnd] using hasBidegree_liftHorizGen (LinearMap.fst R g V)
    (LinearMap.inr R g V) false true (fun _ h ↦ h) (fun _ ↦ rfl) f

/-- `liftHorizFiberFst f` has bidegree `(k - 1) | (b + 1)`. -/
theorem hasBidegree_liftHorizFiberFst {k b : ℕ}
    (f : g [⋀^Fin k]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (V →ₗ[R] g))) :
    HasBidegree (liftHorizFiberFst f) ((k : ℤ) - 1) ((b : ℤ) + 1) := by
  simpa [liftHorizFiberFst] using hasBidegree_liftHorizGen (LinearMap.snd R g V)
    (LinearMap.inl R g V) true false (fun _ h ↦ h) (fun _ ↦ rfl) f

/-- `liftHorizFiberSnd f` has bidegree `k | b`. -/
theorem hasBidegree_liftHorizFiberSnd {k b : ℕ}
    (f : g [⋀^Fin k]→ₗ[R] (V [⋀^Fin b]→ₗ[R] (V →ₗ[R] V))) :
    HasBidegree (liftHorizFiberSnd f) k b := by
  simpa [liftHorizFiberSnd] using hasBidegree_liftHorizGen (LinearMap.snd R g V)
    (LinearMap.inr R g V) true true (fun _ h ↦ h) (fun _ ↦ rfl) f

private lemma hasBidegree_compose_term {p q : ℕ}
    {f : PreLie.PreLieCochain R (g × V) (g × V) p}
    {h : PreLie.PreLieCochain R (g × V) (g × V) q}
    {kf lf kh lh : ℤ} (hf : HasBidegree f kf lf) (hh : HasBidegree h kh lh)
    (isV₂ : Fin q → Bool) {zIsV₂ : Bool} {ys₂ : Fin q → g × V} {z₂ : g × V}
    (hp₂ : IsPureTuple isV₂ zIsV₂ ys₂ z₂)
    (mkFull : (g × V) → (Fin p → g × V)) (mkMask : Bool → (Fin p → Bool))
    (z₁ : g × V) (zIsV₁ : Bool)
    (hpFull : ∀ (b : Bool) (w : g × V), (if b then w.1 = 0 else w.2 = 0) →
      IsPureTuple (mkMask b) zIsV₁ (mkFull w) z₁)
    (hzero : f.apply (mkFull 0) z₁ = 0)
    (totG totV : ℤ)
    (hG : ∀ b : Bool, totG = pureCountG (mkMask b) zIsV₁ + pureCountG isV₂ zIsV₂ -
      (if b then 0 else 1))
    (hV : ∀ b : Bool, totV = pureCountV (mkMask b) zIsV₁ + pureCountV isV₂ zIsV₂ -
      (if b then 1 else 0)) :
    let res := f.apply (mkFull (h.apply ys₂ z₂)) z₁
    if totG = kf + kh + 1 ∧ totV = lf + lh then res.2 = 0
    else if totG = kf + kh ∧ totV = lf + lh + 1 then res.1 = 0
    else res = 0 := by
  have hw := hh.2 isV₂ zIsV₂ ys₂ z₂ hp₂
  dsimp only
  split_ifs at hw with h2a h2b
  · have hres := hf.2 (mkMask false) zIsV₁ (mkFull (h.apply ys₂ z₂)) z₁ (hpFull false _ hw)
    have hG0 := hG false; have hV0 := hV false; simp at hG0 hV0
    split_ifs at hres with h1a h1b <;> split_ifs <;> first | exact hres | omega
  · have hres := hf.2 (mkMask true) zIsV₁ (mkFull (h.apply ys₂ z₂)) z₁ (hpFull true _ hw)
    have hG1 := hG true; have hV1 := hV true; simp at hG1 hV1
    split_ifs at hres with h1a h1b <;> split_ifs <;> first | exact hres | omega
  · have hz : f.apply (mkFull (h.apply ys₂ z₂)) z₁ = 0 := by rw [hw, hzero]
    split_ifs <;> simp [hz]

private lemma hasBidegree_mnCircle2 {p q : ℕ}
    {f : PreLie.PreLieCochain R (g × V) (g × V) p}
    {h : PreLie.PreLieCochain R (g × V) (g × V) q}
    {kf lf kh lh : ℤ} (hf : HasBidegree f kf lf) (hh : HasBidegree h kh lh) :
    HasBidegree (PreLie.mnCircle2 f h) (kf + kh) (lf + lh) := by
  refine ⟨by have := hf.1; have := hh.1; omega, fun isV zIsV ys z hpure ↦ ?_⟩
  have hterm : ∀ σ ∈ PreLie.unshuffle2Finset p q,
      let res := f.apply (fun i ↦ ys (σ (Fin.castAdd q i)))
        (h.apply (fun j ↦ ys (σ (Fin.natAdd p j))) z)
      if pureCountG isV zIsV = kf + kh + 1 ∧ pureCountV isV zIsV = lf + lh then res.2 = 0
      else if pureCountG isV zIsV = kf + kh ∧ pureCountV isV zIsV = lf + lh + 1 then res.1 = 0
      else res = 0 := by
    intro σ _
    dsimp only
    let ys₁ := fun i : Fin p ↦ ys (σ (Fin.castAdd q i))
    let isV₁ := fun i : Fin p ↦ isV (σ (Fin.castAdd q i))
    let ys₂ := fun j : Fin q ↦ ys (σ (Fin.natAdd p j))
    let isV₂ := fun j : Fin q ↦ isV (σ (Fin.natAdd p j))
    have hG : pureCountG isV zIsV =
        (Finset.univ.filter fun i : Fin p ↦ !isV₁ i).card + pureCountG isV₂ zIsV := by
      have hs := filter_neg_card_perm_split isV σ
      simp only [pureCountG, isV₁, isV₂]; omega
    have hV : pureCountV isV zIsV =
        (Finset.univ.filter fun i : Fin p ↦ isV₁ i).card + pureCountV isV₂ zIsV := by
      have hs := filter_card_perm_split isV σ
      simp only [pureCountV, isV₁, isV₂]; omega
    have hw := hh.2 isV₂ zIsV ys₂ z ⟨fun j ↦ hpure.1 _, hpure.2⟩
    split_ifs at hw with h2a h2b
    · have hres := hf.2 isV₁ false ys₁ (h.apply ys₂ z) ⟨fun i ↦ hpure.1 _, hw⟩
      have hGf : pureCountG isV₁ false =
          (Finset.univ.filter fun i : Fin p ↦ !isV₁ i).card + 1 := by simp [pureCountG]
      have hVf : pureCountV isV₁ false =
          (Finset.univ.filter fun i : Fin p ↦ isV₁ i).card := by simp [pureCountV]
      split_ifs at hres with h1a h1b <;> split_ifs <;> first | exact hres | omega
    · have hres := hf.2 isV₁ true ys₁ (h.apply ys₂ z) ⟨fun i ↦ hpure.1 _, hw⟩
      have hGt : pureCountG isV₁ true =
          (Finset.univ.filter fun i : Fin p ↦ !isV₁ i).card := by simp [pureCountG]
      have hVt : pureCountV isV₁ true =
          (Finset.univ.filter fun i : Fin p ↦ isV₁ i).card + 1 := by simp [pureCountV]
      split_ifs at hres with h1a h1b <;> split_ifs <;> first | exact hres | omega
    · have hz : f.apply ys₁ (h.apply ys₂ z) = 0 := by rw [hw, f.apply_zero_right]
      split_ifs <;> rw [hz] <;> simp
  split_ifs with ha hb
  · rw [PreLie.mnCircle2_apply, Prod.snd_sum]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hs := hterm σ hσ; simp only [ha, and_self, ↓reduceIte] at hs
    rw [Prod.smul_snd, hs, smul_zero]
  · rw [PreLie.mnCircle2_apply, Prod.fst_sum]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hs := hterm σ hσ; simp only [hb, and_self, ↓reduceIte] at hs
    split_ifs at hs
    · omega
    · rw [Prod.smul_fst, hs, smul_zero]
  · rw [PreLie.mnCircle2_apply]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hs := hterm σ hσ; simp only [ha, hb, ↓reduceIte] at hs
    rw [hs, smul_zero]

private lemma hasBidegree_mnCircle1 {p q : ℕ}
    {f : PreLie.PreLieCochain R (g × V) (g × V) p}
    {h : PreLie.PreLieCochain R (g × V) (g × V) q}
    {kf lf kh lh : ℤ} (hf : HasBidegree f kf lf) (hh : HasBidegree h kh lh) :
    HasBidegree (PreLie.mnCircle1 f h) (kf + kh) (lf + lh) := by
  cases p with
  | zero =>
    rw [PreLie.mnCircle1_zero_left]
    exact HasBidegree.zero (by have := hf.1; have := hh.1; omega)
  | succ p' =>
    refine ⟨by have := hf.1; have := hh.1; omega, fun isV zIsV ys z hpure ↦ ?_⟩
    let e : Fin (q + 1 + p') ≃ Fin (p' + 1 + q) := finCongr (by omega)
    let ys' := ys ∘ e; let isV' := isV ∘ e
    have hterm : ∀ σ ∈ PreLie.unshuffle3Finset q 1 p',
        let res := f.apply (Fin.cons (α := fun _ ↦ g × V)
          (h.apply (fun i ↦ ys' (σ (Fin.castAdd p' (Fin.castAdd 1 i))))
            (ys' (σ (Fin.castAdd p' (Fin.natAdd q 0)))))
          (fun k ↦ ys' (σ (Fin.natAdd (q + 1) k)))) z
        if pureCountG isV zIsV = kf + kh + 1 ∧ pureCountV isV zIsV = lf + lh then res.2 = 0
        else if pureCountG isV zIsV = kf + kh ∧ pureCountV isV zIsV = lf + lh + 1 then res.1 = 0
        else res = 0 := by
      intro σ _
      refine hasBidegree_compose_term hf hh
        (fun i ↦ isV' (σ (Fin.castAdd p' (Fin.castAdd 1 i))))
        ⟨fun i ↦ hpure.1 (e (σ (Fin.castAdd p' (Fin.castAdd 1 i)))),
          hpure.1 (e (σ (Fin.castAdd p' (Fin.natAdd q 0))))⟩
        (fun w ↦ Fin.cons (α := fun _ ↦ g × V) w (fun k ↦ ys' (σ (Fin.natAdd (q + 1) k))))
        (fun b ↦ Fin.cons (α := fun _ ↦ Bool) b (fun k ↦ isV' (σ (Fin.natAdd (q + 1) k))))
        z zIsV
        (fun b w hw ↦ ⟨fun idx ↦ Fin.cases (by simpa using hw)
          (fun k ↦ by simpa [ys', isV'] using hpure.1 (e (σ (Fin.natAdd (q + 1) k)))) idx,
          hpure.2⟩)
        (f.map_coord_zero (0 : Fin (p' + 1)) (Fin.cons_zero _ _) z)
        (pureCountG isV zIsV) (pureCountV isV zIsV)
        (fun b ↦ ?_) (fun b ↦ ?_)
      · have hs1 := filter_neg_card_perm_split (a := q + 1) (b := p') isV' σ
        have hs2 :
            (Finset.univ.filter fun i : Fin (q + 1) ↦ !isV' (σ (Fin.castAdd p' i))).card =
              (Finset.univ.filter fun i : Fin q ↦
                !isV' (σ (Fin.castAdd p' (Fin.castAdd 1 i)))).card +
                (Finset.univ.filter fun j : Fin 1 ↦
                  !isV' (σ (Fin.castAdd p' (Fin.natAdd q j)))).card :=
          filter_neg_card_perm_split (a := q) (b := 1)
            (fun idx : Fin (q + 1) ↦ isV' (σ (Fin.castAdd p' idx))) 1
        have h1card :
            (Finset.univ.filter fun j : Fin 1 ↦
              !isV' (σ (Fin.castAdd p' (Fin.natAdd q j)))).card =
              if !isV' (σ (Fin.castAdd p' (Fin.natAdd q 0))) then 1 else 0 := by
          rw [Finset.card_filter, Fin.sum_univ_one]
        have hcG : (Finset.univ.filter fun i ↦ !isV' i).card =
            (Finset.univ.filter fun i ↦ !isV i).card := by
          rw [Finset.card_filter, Finset.card_filter]
          exact Equiv.sum_comp e (fun i ↦ if !isV i then (1 : ℕ) else 0)
        have hconsG :
            (Finset.univ.filter fun i : Fin (p' + 1) ↦
              !(Fin.cons (α := fun _ ↦ Bool) b
                (fun k ↦ isV' (σ (Fin.natAdd (q + 1) k))) i)).card =
              (if !b then 1 else 0) +
                (Finset.univ.filter fun k : Fin p' ↦
                  !isV' (σ (Fin.natAdd (q + 1) k))).card := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          simp
        dsimp only [pureCountG]
        rw [← hcG, hs1, hs2, h1card, hconsG]
        dsimp only [isV']
        cases b <;> cases zIsV <;>
          cases hlast : isV (e (σ (Fin.castAdd p' (Fin.natAdd q 0)))) <;>
          simp [hlast] <;>
          omega
      · have hs1 := filter_card_perm_split (a := q + 1) (b := p') isV' σ
        have hs2 :
            (Finset.univ.filter fun i : Fin (q + 1) ↦ isV' (σ (Fin.castAdd p' i))).card =
              (Finset.univ.filter fun i : Fin q ↦
                isV' (σ (Fin.castAdd p' (Fin.castAdd 1 i)))).card +
                (Finset.univ.filter fun j : Fin 1 ↦
                  isV' (σ (Fin.castAdd p' (Fin.natAdd q j)))).card :=
          filter_card_perm_split (a := q) (b := 1)
            (fun idx : Fin (q + 1) ↦ isV' (σ (Fin.castAdd p' idx))) 1
        have h1card :
            (Finset.univ.filter fun j : Fin 1 ↦
              isV' (σ (Fin.castAdd p' (Fin.natAdd q j)))).card =
              if isV' (σ (Fin.castAdd p' (Fin.natAdd q 0))) then 1 else 0 := by
          rw [Finset.card_filter, Fin.sum_univ_one]
        have hcV : (Finset.univ.filter fun i ↦ isV' i).card =
            (Finset.univ.filter fun i ↦ isV i).card := by
          rw [Finset.card_filter, Finset.card_filter]
          exact Equiv.sum_comp e (fun i ↦ if isV i then (1 : ℕ) else 0)
        have hconsV :
            (Finset.univ.filter fun i : Fin (p' + 1) ↦
              Fin.cons (α := fun _ ↦ Bool) b
                (fun k ↦ isV' (σ (Fin.natAdd (q + 1) k))) i).card =
              (if b then 1 else 0) +
                (Finset.univ.filter fun k : Fin p' ↦
                  isV' (σ (Fin.natAdd (q + 1) k))).card := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          simp
        dsimp only [pureCountV]
        rw [← hcV, hs1, hs2, h1card, hconsV]
        dsimp only [isV']
        cases b <;> cases zIsV <;>
          cases hlast : isV (e (σ (Fin.castAdd p' (Fin.natAdd q 0)))) <;>
          simp [hlast] <;>
          omega
    split_ifs with ha hb
    · rw [PreLie.mnCircle1_succ_apply, Prod.snd_sum]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hs := hterm σ hσ; simp only [ha, and_self, ↓reduceIte] at hs
      dsimp only [ys', e] at hs
      rw [Prod.smul_snd, hs, smul_zero]
    · rw [PreLie.mnCircle1_succ_apply, Prod.fst_sum]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hs := hterm σ hσ; simp only [hb, and_self, ↓reduceIte] at hs
      split_ifs at hs
      · omega
      · dsimp only [ys', e] at hs
        rw [Prod.smul_fst, hs, smul_zero]
    · rw [PreLie.mnCircle1_succ_apply]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hs := hterm σ hσ; simp only [ha, hb, ↓reduceIte] at hs
      dsimp only [ys', e] at hs
      rw [hs, smul_zero]

private lemma hasBidegree_mnCircle {p q : ℕ}
    {f : PreLie.PreLieCochain R (g × V) (g × V) p}
    {h : PreLie.PreLieCochain R (g × V) (g × V) q}
    {kf lf kh lh : ℤ} (hf : HasBidegree f kf lf) (hh : HasBidegree h kh lh) :
    HasBidegree (PreLie.mnCircle f h) (kf + kh) (lf + lh) := by
  rw [PreLie.mnCircle_def]
  exact HasBidegree.add (hasBidegree_mnCircle1 hf hh)
    (hasBidegree_zsmul _ (hasBidegree_mnCircle2 hf hh))

/-- **Bidegree additivity under the Matsushima--Nijenhuis bracket** (Lemma `\ref{bidegree-1}`):
if `f` has bidegree `kf | lf` and `h` has bidegree `kh | lh`, then `PreLie.mnBracket f h` has
bidegree `(kf + kh) | (lf + lh)`. -/
theorem HasBidegree.mnBracket {p q : ℕ}
    {f : PreLie.PreLieCochain R (g × V) (g × V) p}
    {h : PreLie.PreLieCochain R (g × V) (g × V) q}
    {kf lf kh lh : ℤ} (hf : HasBidegree f kf lf) (hh : HasBidegree h kh lh) :
    HasBidegree (PreLie.mnBracket f h) (kf + kh) (lf + lh) := by
  rw [PreLie.mnBracket_def]
  have h1 := hasBidegree_mnCircle hf hh
  have h2 := HasBidegree.domCongr (Nat.add_comm q p) (hasBidegree_mnCircle hh hf)
  have h2' : HasBidegree ((PreLie.mnCircle h f).domCongr (Nat.add_comm q p))
      (kf + kh) (lf + lh) := by rwa [add_comm kh kf, add_comm lh lf] at h2
  exact hasBidegree_sub h1 (hasBidegree_zsmul _ h2')

end HorizontalLiftAndBidegree

/-! ### 2. Maurer--Cartan Characterizations of Representations -/

section MaurerCartanRep
variable {R H g V : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

private lemma unshuffle2Finset_one_one :
    PreLie.unshuffle2Finset 1 1 = {1, Equiv.swap (0 : Fin 2) 1} := by
  ext σ; revert σ; decide

private lemma unshuffle3Finset_one_one_zero :
    PreLie.unshuffle3Finset 1 1 0 = {1, Equiv.swap (0 : Fin 2) 1} := by
  ext σ; revert σ; decide

private lemma mnCircle_ofBilin_apply (mul₁ mul₂ : H →ₗ[R] H →ₗ[R] H)
    (xs : Fin 2 → H) (z : H) :
    (PreLie.mnCircle (PreLie.PreLieCochain.ofBilin mul₁)
      (PreLie.PreLieCochain.ofBilin mul₂)).apply xs z =
      mul₁ (mul₂ (xs 0) (xs 1)) z - mul₁ (mul₂ (xs 1) (xs 0)) z -
        mul₁ (xs 0) (mul₂ (xs 1) z) + mul₁ (xs 1) (mul₂ (xs 0) z) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by decide
  have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  rw [PreLie.mnCircle_apply, PreLie.mnCircle1_succ_apply, PreLie.mnCircle2_apply,
    unshuffle3Finset_one_one_zero, unshuffle2Finset_one_one,
    Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [Equiv.Perm.sign_one, hswap, Units.smul_def, Units.val_one, Units.val_neg,
    one_zsmul, neg_one_zsmul, PreLie.PreLieCochain.ofBilin_apply, Equiv.Perm.coe_one, id_eq,
    Function.comp_apply, finCongr_refl, Equiv.refl_apply, Fin.castAdd_zero,
    Fin.natAdd_eq_addNat, Fin.cons_zero, Nat.mul_one, pow_one]
  abel

private lemma mnCircle_ofBilin_self_eq_zero_iff (mul : H →ₗ[R] H →ₗ[R] H) :
    PreLie.mnCircle (PreLie.PreLieCochain.ofBilin mul)
      (PreLie.PreLieCochain.ofBilin mul) = 0 ↔ LinearMap.IsLeftSymmetric mul := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun P ↦ P.apply ![x, y] z) h
    rw [mnCircle_ofBilin_apply, PreLie.PreLieCochain.zero_apply] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    simp only [LinearMap.mulAssociator_apply]
    exact sub_eq_zero.mp (by rw [← h0]; abel)
  · ext xs z
    rw [mnCircle_ofBilin_apply, PreLie.PreLieCochain.zero_apply]
    have ha := sub_eq_zero.mpr (h (xs 0) (xs 1) z)
    simp only [LinearMap.mulAssociator_apply] at ha
    exact eq_of_sub_eq_zero (by rw [sub_zero, ← ha]; abel)

private lemma mnBracket_ofBilin_eq_zero_iff (mul₁ mul₂ : H →ₗ[R] H →ₗ[R] H) :
    PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₁)
      (PreLie.PreLieCochain.ofBilin mul₂) = 0 ↔
      ∀ x y z : H,
        mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
          mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z) = 0 := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun P ↦ P.apply ![x, y] z) h
    rw [PreLie.mnBracket_apply, PreLie.PreLieCochain.domCongr_apply,
      mnCircle_ofBilin_apply, mnCircle_ofBilin_apply, PreLie.PreLieCochain.zero_apply] at h0
    simp only [Nat.mul_one, pow_one, neg_one_zsmul, sub_neg_eq_add, Function.comp_apply,
      finCongr_refl, Equiv.refl_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0
    rw [← h0]; abel
  · ext xs z
    rw [PreLie.mnBracket_apply, PreLie.PreLieCochain.domCongr_apply,
      mnCircle_ofBilin_apply, mnCircle_ofBilin_apply, PreLie.PreLieCochain.zero_apply]
    simp only [Nat.mul_one, pow_one, neg_one_zsmul, sub_neg_eq_add, Function.comp_apply,
      finCongr_refl, Equiv.refl_apply]
    have hc := h (xs 0) (xs 1) z
    rw [← hc]; abel

/-- **Maurer--Cartan characterization of pre-Lie representations**
(Proposition `\ref{MC-prelierep}`): if `(ρ, μ)` is a representation of a left-symmetric
multiplication `mul` on `V`, then `(π + ρ + μ) ∘ (π + ρ + μ) = 0`. -/
theorem IsLeftSymmetricRep.mnCircle_semidirect_eq_zero {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (hmul : LinearMap.IsLeftSymmetric mul)
    (hrep : LinearMap.IsLeftSymmetricRep mul ρ μ) :
    PreLie.mnCircle (liftRepBilin mul ρ μ) (liftRepBilin mul ρ μ) = 0 :=
  (mnCircle_ofBilin_self_eq_zero_iff _).mpr
    (LinearMap.isLeftSymmetric_preLieSemidirectBilin_iff.mpr ⟨hmul, hrep⟩)

/-- **Maurer--Cartan bracket characterization of pre-Lie representations**
(Proposition `\ref{MC-prelierep}`): if `(ρ, μ)` is a representation of a left-symmetric
multiplication `mul` on `V`, then `[π + ρ + μ, π + ρ + μ]^{MN} = 0`. -/
theorem IsLeftSymmetricRep.mnBracket_semidirect_eq_zero {mul : g →ₗ[R] g →ₗ[R] g}
    {ρ μ : g →ₗ[R] Module.End R V} (hmul : LinearMap.IsLeftSymmetric mul)
    (hrep : LinearMap.IsLeftSymmetricRep mul ρ μ) :
    PreLie.mnBracket (liftRepBilin mul ρ μ) (liftRepBilin mul ρ μ) = 0 := by
  rw [PreLie.mnBracket_def, IsLeftSymmetricRep.mnCircle_semidirect_eq_zero hmul hrep]
  simp

/-- **Mixed Maurer--Cartan bracket for compatible pre-Lie representations**
(Proposition `\ref{pro:MC}`): if `(ρ, μ, ρ', μ')` is a representation of a compatible pre-Lie
algebra `(mul₁, mul₂)` on `V`, then `[π₁ + ρ + μ, π₂ + ρ' + μ']^{MN} = 0`. -/
theorem IsCompatiblePreLieRep.mnBracket_semidirect_eq_zero {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    PreLie.mnBracket (liftRepBilin mul₁ ρ μ) (liftRepBilin mul₂ ρ' μ') = 0 :=
  (mnBracket_ofBilin_eq_zero_iff _ _).mpr
    (isCompatiblePreLie_preLieSemidirectBilin_iff.mpr ⟨h, hrep⟩).compat_apply

/-- **Bidifferential Maurer--Cartan characterization of compatible pre-Lie representations**
(Proposition `\ref{pro:MC}`): for any representation `(ρ, μ, ρ', μ')` of `(mul₁, mul₂)`, the
pair `(π₁ + ρ + μ, π₂ + ρ' + μ')` satisfies all three Maurer--Cartan equations in
`PreLie.PreLieCochain R (g × V) (g × V) 1`. -/
theorem IsCompatiblePreLieRep.bidiffMaurerCartan_semidirect {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    PreLie.mnCircle (liftRepBilin mul₁ ρ μ) (liftRepBilin mul₁ ρ μ) = 0 ∧
      PreLie.mnCircle (liftRepBilin mul₂ ρ' μ') (liftRepBilin mul₂ ρ' μ') = 0 ∧
      PreLie.mnBracket (liftRepBilin mul₁ ρ μ) (liftRepBilin mul₂ ρ' μ') = 0 :=
  ⟨IsLeftSymmetricRep.mnCircle_semidirect_eq_zero h.isLeftSymmetric_left
      hrep.isLeftSymmetricRep_left,
    IsLeftSymmetricRep.mnCircle_semidirect_eq_zero h.isLeftSymmetric_right
      hrep.isLeftSymmetricRep_right,
    hrep.mnBracket_semidirect_eq_zero h⟩

end MaurerCartanRep

end Papers.arxiv_2302_07178
