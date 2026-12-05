module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "On exterior powers of
   reflection representations", arXiv:2306.16946, https://arxiv.org/abs/2306.16946, DOI:
   https://doi.org/10.1017/S0004972723000965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.arxiv_2306_16946.Reflection
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Exterior Powers and Reflection Eigenspaces

This module formalizes the first part of Section 3 of Hongsheng Hu,
*On exterior powers of reflection representations* (`arXiv:2306.16946`), under standard Lean
axioms:

1. `exteriorPowerBasis`, `finrank_exteriorPower`: induced basis of $\bigwedge^d V$ and the
   dimension formula $\dim \bigwedge^d V = \binom{n}{d}$.
2. `posEigenspace`, `negEigenspace`: the eigenspaces $V_{d,s}^+$ (for eigenvalue $1$) and
   $V_{d,s}^-$ (for eigenvalue $\lambda_s$) of a reflection $s$ acting on $\bigwedge^d V$.
3. `posEigenspaceBasis`, `negEigenspaceBasis`, `isCompl_posEigenspace_negEigenspace`,
   `finrank_posEigenspace`, `finrank_negEigenspace`: explicit bases of $V_{d,s}^+$ and
   $V_{d,s}^-$ from a basis of $H_s$ and a reflection vector $\alpha_s$, direct-sum splitting
   $\bigwedge^d V = V_{d,s}^+ \oplus V_{d,s}^-$, and dimensions $\binom{n-1}{d}$ and
   $\binom{n-1}{d-1}$ (with $\dim V_{0,s}^- = 0$).
4. `posEigenspace_eq_range_exteriorPower_subtype`, `negEigenspaceBasisOfExtend`: identification
   $V_{d,s}^+ = \bigwedge^d H_s$ and the basis of $V_{d,s}^-$ obtained from an arbitrary extension
   of $\alpha_s$ to a basis of $V$.
5. `iInf_span_image_basis_eq`: intersection of subspaces spanned by subsets of a common basis.

## Main declarations

- `Papers.arxiv_2306_16946.exteriorPowerBasis`
- `Papers.arxiv_2306_16946.finrank_exteriorPower`
- `Papers.arxiv_2306_16946.posEigenspace`
- `Papers.arxiv_2306_16946.negEigenspace`
- `Papers.arxiv_2306_16946.mem_posEigenspace_iff`
- `Papers.arxiv_2306_16946.mem_negEigenspace_iff`
- `Papers.arxiv_2306_16946.posEigenspace_zero`
- `Papers.arxiv_2306_16946.negEigenspace_zero`
- `Papers.arxiv_2306_16946.basis_exteriorPower_mem_negEigenspace`
- `Papers.arxiv_2306_16946.posEigenspaceBasis`
- `Papers.arxiv_2306_16946.coe_posEigenspaceBasis_apply`
- `Papers.arxiv_2306_16946.negEigenspaceBasis`
- `Papers.arxiv_2306_16946.coe_negEigenspaceBasis_apply`
- `Papers.arxiv_2306_16946.isCompl_posEigenspace_negEigenspace`
- `Papers.arxiv_2306_16946.finrank_posEigenspace`
- `Papers.arxiv_2306_16946.finrank_negEigenspace`
- `Papers.arxiv_2306_16946.posEigenspace_eq_range_exteriorPower_subtype`
- `Papers.arxiv_2306_16946.negEigenspaceBasisOfExtend`
- `Papers.arxiv_2306_16946.coe_negEigenspaceBasisOfExtend_apply`
- `Papers.arxiv_2306_16946.iInf_span_image_basis_eq`

## Source correspondence

- `exterior-powers.tex`:
  - `\label{lem-wedge-basis}`: `exteriorPowerBasis`, `finrank_exteriorPower`
  - `\eqref{eq-Vds}`: `posEigenspace`, `negEigenspace`
  - `\label{lem-basis-1}`, `\eqref{eq-lem-basis-1}`, `\eqref{eq-lem-basis-2}`:
    `posEigenspaceBasis`, `negEigenspaceBasis`, `negEigenspace_zero`,
    `isCompl_posEigenspace_negEigenspace`, `finrank_posEigenspace`, `finrank_negEigenspace`
  - `\label{cor-eigen-basis}`,
    `\eqref{eq-basis-3}`: `posEigenspace_eq_range_exteriorPower_subtype`,
    `negEigenspaceBasisOfExtend`
  - `\label{lem-cap}`: `iInf_span_image_basis_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16946

section ExteriorBasis

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A basis `b` of `V` indexed by a linearly ordered type `ι` induces a basis `b.exteriorPower d`
of `⋀[F]^d V` indexed by `d`-element subsets of `ι`. -/
noncomputable def exteriorPowerBasis {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι F V) (d : ℕ) :
    Module.Basis (Set.powersetCard ι d) F (⋀[F]^d V) :=
  b.exteriorPower d

/-- Unfolding equation for `exteriorPowerBasis`. -/
theorem exteriorPowerBasis_def {ι : Type*} [LinearOrder ι] (b : Module.Basis ι F V) (d : ℕ) :
    exteriorPowerBasis b d = b.exteriorPower d := by
  rfl

/-- Evaluation of `exteriorPowerBasis` on a `d`-element subset. -/
@[simp]
theorem exteriorPowerBasis_apply {ι : Type*} [LinearOrder ι] (b : Module.Basis ι F V) (d : ℕ)
    (S : Set.powersetCard ι d) :
    exteriorPowerBasis b d S = b.exteriorPower d S := by
  rfl

/-- The `d`-th exterior power of a finite-dimensional vector space `V` has dimension
`Nat.choose (Module.finrank F V) d`. -/
theorem finrank_exteriorPower [FiniteDimensional F V] (d : ℕ) :
    Module.finrank F (⋀[F]^d V) = Nat.choose (Module.finrank F V) d :=
  _root_.exteriorPower.finrank_eq F V d

end ExteriorBasis

section ReflectionEigenspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The `1`-eigenspace `V_{d,s}^+` of `⋀^d s` acting on `⋀[F]^d V`. -/
noncomputable def posEigenspace (s : Module.End F V) (d : ℕ) : Submodule F (⋀[F]^d V) :=
  Module.End.eigenspace (_root_.exteriorPower.map d s) 1

/-- Unfolding equation for `posEigenspace`. -/
theorem posEigenspace_def (s : Module.End F V) (d : ℕ) :
    posEigenspace s d = Module.End.eigenspace (_root_.exteriorPower.map d s) 1 := by
  rfl

/-- The `lam`-eigenspace `V_{d,s}^-` of `⋀^d s` acting on `⋀[F]^d V`. -/
noncomputable def negEigenspace (s : Module.End F V) (lam : F) (d : ℕ) :
    Submodule F (⋀[F]^d V) :=
  Module.End.eigenspace (_root_.exteriorPower.map d s) lam

/-- Unfolding equation for `negEigenspace`. -/
theorem negEigenspace_def (s : Module.End F V) (lam : F) (d : ℕ) :
    negEigenspace s lam d = Module.End.eigenspace (_root_.exteriorPower.map d s) lam := by
  rfl

/-- Membership characterization for the `1`-eigenspace `posEigenspace s d`. -/
@[simp]
theorem mem_posEigenspace_iff {s : Module.End F V} {d : ℕ} {v : ⋀[F]^d V} :
    v ∈ posEigenspace s d ↔ _root_.exteriorPower.map d s v = v := by
  simp [posEigenspace]

/-- Membership characterization for the `lam`-eigenspace `negEigenspace s lam d`. -/
@[simp]
theorem mem_negEigenspace_iff {s : Module.End F V} {lam : F} {d : ℕ} {v : ⋀[F]^d V} :
    v ∈ negEigenspace s lam d ↔ _root_.exteriorPower.map d s v = lam • v := by
  simp [negEigenspace]

/-- In degree `0`, every linear endomorphism acts trivially on `⋀[F]^0 V`, so `V_{0,s}^+ = ⊤`. -/
theorem posEigenspace_zero (s : Module.End F V) : posEigenspace s 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_posEigenspace_iff]
  apply (_root_.exteriorPower.zeroEquiv F V).injective
  have hnat := LinearMap.congr_fun (_root_.exteriorPower.zeroEquiv_naturality s) v
  simpa using hnat

/-- In degree `0`, the `lam`-eigenspace of `⋀^0 s` vanishes whenever `lam ≠ 1`. -/
theorem negEigenspace_zero {s : Module.End F V} {lam : F} (hlam1 : lam ≠ 1) :
    negEigenspace s lam 0 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [mem_negEigenspace_iff] at hv
  have hv1 : _root_.exteriorPower.map 0 s v = v :=
    mem_posEigenspace_iff.mp (posEigenspace_zero s ▸ Submodule.mem_top)
  have hsub : (lam - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hv, hv1, sub_self]
  have hv0 : v = 0 := (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam1)
  simp [hv0]

/-- For any basis `b : Module.Basis (Fin (m + 1)) F V` with `b 0 = α`, where `α` is a reflection
vector of `s` with eigenvalue `lam`, every basis vector `b.exteriorPower d S` with `0 ∈ S` belongs
to `negEigenspace s lam d`. -/
theorem basis_exteriorPower_mem_negEigenspace [FiniteDimensional F V] {m : ℕ}
    (b : Module.Basis (Fin (m + 1)) F V) {s : Module.End F V} (hs : IsGeneralizedReflection s)
    {α : V} (hα : IsReflectionVector s α) {lam : F} (hlam : s α = lam • α)
    (hb0 : b 0 = α) (d : ℕ) (S : Set.powersetCard (Fin (m + 1)) d)
    (h0 : (0 : Fin (m + 1)) ∈ S.val) :
    b.exteriorPower d S ∈ negEigenspace s lam d := by
  obtain ⟨f, -, hf⟩ := lem_refl hs hα
  rw [mem_negEigenspace_iff, _root_.exteriorPower.basis_apply,
    _root_.exteriorPower.ιMulti_family, _root_.exteriorPower.map_apply_ιMulti]
  set emb := Set.powersetCard.ofFinEmbEquiv.symm S
  obtain ⟨j₀, hj₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S 0).mpr h0
  cases d with
  | zero => exact Fin.elim0 j₀
  | succ d' =>
    have hj₀_eq : j₀ = 0 := by
      have hle : emb 0 ≤ emb j₀ := emb.monotone (Fin.zero_le j₀)
      rw [hj₀] at hle
      exact emb.injective (hj₀.trans (le_antisymm hle (Fin.zero_le _)).symm)
    subst hj₀_eq
    have hbemb0 : b (emb 0) = α := by rw [hj₀, hb0]
    let x' : Fin (d' + 1) → V := Function.update (s ∘ (b ∘ emb)) 0 α
    have hcomp : s ∘ (b ∘ emb) = Function.update x' 0 (lam • α) := by
      ext j
      by_cases hj : j = 0
      · subst hj
        simp [hbemb0, hlam]
      · simp [x', hj]
    rw [hcomp, (_root_.exteriorPower.ιMulti F (d' + 1)).map_update_smul x' 0 lam α]
    have hupd : Function.update x' 0 α = x' := by simp [x']
    rw [hupd]
    congr 1
    refine (Submodule.ιMulti_eq_of_sub_mem (F ∙ α) {0} ?_ ?_ ?_ ?_).symm
    · rw [finrank_span_singleton hα.2, Finset.card_singleton]
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      simp [hbemb0, Submodule.mem_span_singleton_self]
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      simp [x', hbemb0]
    · intro i hi
      have hi0 : i ≠ 0 := Finset.notMem_singleton.mp hi
      have hsub : b (emb i) - x' i = (-f (b (emb i))) • α := by
        simp only [x', Function.update_of_ne hi0, Function.comp_apply, hf]
        module
      dsimp only [Function.comp_apply]
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self α)

/-- Cardinality of `Set.powersetCard (Fin m) d` equals `Nat.choose m d`. -/
private theorem card_powersetCard_fin (m d : ℕ) :
    Fintype.card (Set.powersetCard (Fin m) d) = Nat.choose m d := by
  rw [← Module.finrank_eq_card_basis ((Pi.basisFun ℚ (Fin m)).exteriorPower d),
    finrank_exteriorPower (F := ℚ) (V := Fin m → ℚ) d, Module.finrank_pi, Fintype.card_fin]

/-- Order embedding `Fin.succ : Fin m ↪o Fin (m + 1)`. -/
private def succOrderEmb (m : ℕ) : Fin m ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ

/-- Map a `d`-element subset of `Fin m` to the corresponding `d`-element subset of `Fin (m + 1)`
avoiding `0`. -/
private def toPosSubset {m d : ℕ} (T : Set.powersetCard (Fin m) d) :
    Set.powersetCard (Fin (m + 1)) d :=
  Set.powersetCard.ofFinEmbEquiv ((Set.powersetCard.ofFinEmbEquiv.symm T).trans (succOrderEmb m))

private theorem notMem_toPosSubset_zero {m d : ℕ} (T : Set.powersetCard (Fin m) d) :
    (0 : Fin (m + 1)) ∉ (toPosSubset T).val := by
  change (0 : Fin (m + 1)) ∉ toPosSubset T
  rw [toPosSubset, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  rintro ⟨j, hj⟩
  exact Fin.succ_ne_zero _ hj

private theorem toPosSubset_injective {m d : ℕ} :
    Function.Injective (toPosSubset (m := m) (d := d)) := by
  intro T₁ T₂ h
  apply Set.powersetCard.ofFinEmbEquiv.symm.injective
  have h' := Set.powersetCard.ofFinEmbEquiv.injective h
  ext j
  exact congrArg Fin.val (Fin.succ_injective m (DFunLike.congr_fun h' j))

private theorem range_toPosSubset (m d : ℕ) :
    Set.range (toPosSubset (m := m) (d := d)) =
      {S : Set.powersetCard (Fin (m + 1)) d | (0 : Fin (m + 1)) ∉ S.val} := by
  ext S
  constructor
  · rintro ⟨T, rfl⟩
    exact notMem_toPosSubset_zero T
  · intro h0
    set f := Set.powersetCard.ofFinEmbEquiv.symm S
    have hf0 : ∀ j : Fin d, f j ≠ 0 := by
      intro j hj
      have hmem : f j ∈ S.val :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S (f j)).mp ⟨j, rfl⟩
      exact h0 (hj ▸ hmem)
    let g : Fin d ↪o Fin m :=
      OrderEmbedding.ofStrictMono (fun j ↦ Fin.pred (f j) (hf0 j)) (by
        intro a b hab
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
        exact f.strictMono hab)
    refine ⟨Set.powersetCard.ofFinEmbEquiv g, ?_⟩
    rw [toPosSubset, Equiv.symm_apply_apply]
    have hcomp : g.trans (succOrderEmb m) = f := by
      ext j
      exact congrArg Fin.val (Fin.succ_pred (f j) (hf0 j))
    rw [hcomp, Equiv.apply_symm_apply]

/-- Prepend `0` to a strictly increasing map `Fin d ↪o Fin m`, yielding an order embedding
`Fin (d + 1) ↪o Fin (m + 1)`. -/
private def consZeroOrderEmb {m d : ℕ} (f : Fin d ↪o Fin m) : Fin (d + 1) ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons (0 : Fin (m + 1)) (Fin.succ ∘ f)) (by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ j => exact Fin.succ_pos _
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ j => exact Fin.succ_lt_succ_iff.mpr (f.strictMono (Fin.succ_lt_succ_iff.mp hab)))

/-- Map a `d`-element subset of `Fin m` to the `(d + 1)`-element subset of `Fin (m + 1)` obtained
by shifting by `Fin.succ` and inserting `0`. -/
private def toNegSubset {m d : ℕ} (T : Set.powersetCard (Fin m) d) :
    Set.powersetCard (Fin (m + 1)) (d + 1) :=
  Set.powersetCard.ofFinEmbEquiv (consZeroOrderEmb (Set.powersetCard.ofFinEmbEquiv.symm T))

private theorem mem_toNegSubset_zero {m d : ℕ} (T : Set.powersetCard (Fin m) d) :
    (0 : Fin (m + 1)) ∈ (toNegSubset T).val := by
  change (0 : Fin (m + 1)) ∈ toNegSubset T
  rw [toNegSubset, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨0, rfl⟩

private theorem toNegSubset_injective {m d : ℕ} :
    Function.Injective (toNegSubset (m := m) (d := d)) := by
  intro T₁ T₂ h
  apply Set.powersetCard.ofFinEmbEquiv.symm.injective
  have h' := Set.powersetCard.ofFinEmbEquiv.injective h
  ext j
  exact congrArg Fin.val (Fin.succ_injective m (DFunLike.congr_fun h' j.succ))

private theorem range_toNegSubset (m d : ℕ) :
    Set.range (toNegSubset (m := m) (d := d)) =
      {S : Set.powersetCard (Fin (m + 1)) (d + 1) | (0 : Fin (m + 1)) ∈ S.val} := by
  ext S
  constructor
  · rintro ⟨T, rfl⟩
    exact mem_toNegSubset_zero T
  · intro h0
    set f := Set.powersetCard.ofFinEmbEquiv.symm S
    obtain ⟨j₀, hj₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S 0).mpr h0
    have hf_zero : f 0 = 0 := by
      have hle : f 0 ≤ f j₀ := f.monotone (Fin.zero_le j₀)
      rw [hj₀] at hle
      exact le_antisymm hle (Fin.zero_le _)
    have hf_succ : ∀ j : Fin d, f j.succ ≠ 0 := by
      intro j hj
      have hlt : f 0 < f j.succ := f.strictMono (Fin.succ_pos j)
      rw [hf_zero, hj] at hlt
      exact lt_irrefl _ hlt
    let g : Fin d ↪o Fin m :=
      OrderEmbedding.ofStrictMono (fun j ↦ Fin.pred (f j.succ) (hf_succ j)) (by
        intro a b hab
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
        exact f.strictMono (Fin.succ_lt_succ_iff.mpr hab))
    refine ⟨Set.powersetCard.ofFinEmbEquiv g, ?_⟩
    rw [toNegSubset, Equiv.symm_apply_apply]
    have hcomp : consZeroOrderEmb g = f := by
      ext j
      cases j using Fin.cases with
      | zero => exact congrArg Fin.val hf_zero.symm
      | succ i => exact congrArg Fin.val (Fin.succ_pred (f i.succ) (hf_succ i))
    rw [hcomp, Equiv.apply_symm_apply]

/-- Equivalence between `d`-element subsets of `Fin m` and `(d + 1)`-element subsets of
`Fin (m + 1)` containing `0`. -/
private noncomputable def toNegSubsetEquiv (m d : ℕ) :
    Set.powersetCard (Fin m) d ≃
      {S : Set.powersetCard (Fin (m + 1)) (d + 1) // (0 : Fin (m + 1)) ∈ S.val} :=
  Equiv.ofBijective (fun T ↦ ⟨toNegSubset T, mem_toNegSubset_zero T⟩)
    ⟨fun _ _ h ↦ toNegSubset_injective (congrArg Subtype.val h),
     fun ⟨S, hS⟩ ↦ by
       have hmem : S ∈ Set.range (toNegSubset (m := m) (d := d)) := by
         rw [range_toNegSubset]
         exact hS
       obtain ⟨T, rfl⟩ := hmem
       exact ⟨T, rfl⟩⟩

/-- Build the adapted basis `{α, v_0, ..., v_{m-1}}` of `V` from a basis `bH` of `H_s` and a
reflection vector `α`. -/
private noncomputable def adaptedBasisOfHyperplane [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s))
    {α : V} (hα : IsReflectionVector s α) :
    Module.Basis (Fin (m + 1)) F V :=
  let bα : Module.Basis Unit F (F ∙ α) :=
    (Module.Basis.singleton Unit F).map (LinearEquiv.toSpanNonzeroSingleton F V α hα.2)
  let eCompl : (reflectionHyperplane s × (F ∙ α)) ≃ₗ[F] V :=
    Submodule.prodEquivOfIsCompl (reflectionHyperplane s) (F ∙ α)
      (isCompl_reflectionHyperplane_span hs hα)
  let eFin : Fin (m + 1) ≃ Fin m ⊕ Unit :=
    { toFun := Fin.cases (Sum.inr ()) Sum.inl
      invFun := Sum.elim Fin.succ (fun _ ↦ 0)
      left_inv := fun i ↦ by cases i using Fin.cases <;> rfl
      right_inv := fun x ↦ by rcases x with i | ⟨⟩ <;> rfl }
  ((bH.prod bα).map eCompl).reindex eFin.symm

private theorem adaptedBasisOfHyperplane_zero [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s))
    {α : V} (hα : IsReflectionVector s α) :
    adaptedBasisOfHyperplane hs bH hα 0 = α := by
  dsimp only [adaptedBasisOfHyperplane]
  simp [Submodule.coe_prodEquivOfIsCompl']

private theorem adaptedBasisOfHyperplane_succ [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s))
    {α : V} (hα : IsReflectionVector s α) (i : Fin m) :
    adaptedBasisOfHyperplane hs bH hα i.succ = (bH i : V) := by
  dsimp only [adaptedBasisOfHyperplane]
  simp [Submodule.coe_prodEquivOfIsCompl']

private theorem adaptedBasis_exteriorPower_toPosSubset [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s))
    {α : V} (hα : IsReflectionVector s α) (d : ℕ) (T : Set.powersetCard (Fin m) d) :
    (adaptedBasisOfHyperplane hs bH hα).exteriorPower d (toPosSubset T) =
      _root_.exteriorPower.map d (reflectionHyperplane s).subtype (bH.exteriorPower d T) := by
  rw [_root_.exteriorPower.basis_apply, _root_.exteriorPower.basis_apply,
    _root_.exteriorPower.ιMulti_family, _root_.exteriorPower.ιMulti_family,
    _root_.exteriorPower.map_apply_ιMulti, toPosSubset, Equiv.symm_apply_apply]
  congr 1
  ext j
  exact adaptedBasisOfHyperplane_succ hs bH hα (Set.powersetCard.ofFinEmbEquiv.symm T j)

private theorem adaptedBasis_exteriorPower_toNegSubset [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s))
    {α : V} (hα : IsReflectionVector s α) (d : ℕ) (T : Set.powersetCard (Fin m) d) :
    (adaptedBasisOfHyperplane hs bH hα).exteriorPower (d + 1) (toNegSubset T) =
      TauCeti.ExteriorAlgebra.wedgeLeft α d
        (_root_.exteriorPower.map d (reflectionHyperplane s).subtype (bH.exteriorPower d T)) := by
  rw [_root_.exteriorPower.basis_apply, _root_.exteriorPower.basis_apply,
    _root_.exteriorPower.ιMulti_family, _root_.exteriorPower.ιMulti_family,
    _root_.exteriorPower.map_apply_ιMulti, TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti,
    toNegSubset, Equiv.symm_apply_apply]
  congr 1
  ext j
  cases j using Fin.cases with
  | zero => exact adaptedBasisOfHyperplane_zero hs bH hα
  | succ i =>
    exact adaptedBasisOfHyperplane_succ hs bH hα (Set.powersetCard.ofFinEmbEquiv.symm T i)

private theorem map_subtype_mem_posEigenspace {s : Module.End F V} (d : ℕ)
    (x : ⋀[F]^d (reflectionHyperplane s)) :
    _root_.exteriorPower.map d (reflectionHyperplane s).subtype x ∈ posEigenspace s d := by
  rw [mem_posEigenspace_iff, ← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp]
  have hcomp : s.comp (reflectionHyperplane s).subtype = (reflectionHyperplane s).subtype := by
    ext v
    exact mem_reflectionHyperplane_iff.mp v.property
  rw [hcomp]

private theorem disjoint_posEigenspace_negEigenspace {s : Module.End F V} {lam : F}
    (hlam1 : lam ≠ 1) (d : ℕ) :
    Disjoint (posEigenspace s d) (negEigenspace s lam d) := by
  rw [Submodule.disjoint_def]
  intro v hv1 hvlam
  rw [mem_posEigenspace_iff] at hv1
  rw [mem_negEigenspace_iff] at hvlam
  have hsub : (lam - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hvlam, hv1, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam1)

/-- If `U` and `W` are disjoint submodules of `E` and every vector of a finite basis `eb` of `E`
belongs to `U` when `p i` holds and to `W` otherwise, then any family `v : κ → U` whose coercion
equals `eb ∘ g` for an injection `g : κ → ι` with `Set.range g = {i | p i}` is a basis of `U`. -/
private noncomputable def basisOfDisjointPartition {E ι κ : Type*} [AddCommGroup E] [Module F E]
    [Finite ι] {U W : Submodule F E} (hdisj : Disjoint U W) (eb : Module.Basis ι F E)
    (p : ι → Prop) (hU : ∀ i, p i → eb i ∈ U) (hW : ∀ i, ¬ p i → eb i ∈ W)
    {g : κ → ι} (hg_inj : Function.Injective g) (hg_range : Set.range g = {i | p i})
    (v : κ → U) (hv : U.subtype ∘ v = eb ∘ g) :
    Module.Basis κ F U := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hli : LinearIndependent F v := by
    have hcomp : LinearIndependent F (U.subtype ∘ v) := by
      rw [hv]
      exact eb.linearIndependent.comp g hg_inj
    exact hcomp.of_comp U.subtype
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    rintro ⟨x, hx⟩ -
    let x₁ : E := ∑ i ∈ Finset.univ with p i, eb.repr x i • eb i
    let x₂ : E := ∑ i ∈ Finset.univ with ¬ p i, eb.repr x i • eb i
    have hx_eq : x₁ + x₂ = x :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ p (fun i ↦ eb.repr x i • eb i)).trans
        (eb.sum_repr x)
    have hx₁_span : x₁ ∈ Submodule.span F (eb '' {i | p i}) :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
    have hx₁_U : x₁ ∈ U :=
      Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hU i hi) hx₁_span
    have hx₂_W : x₂ ∈ W :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (hW i (Finset.mem_filter.mp hi).2)
    have hx₂_zero : x₂ = 0 :=
      Submodule.disjoint_def.mp hdisj x₂ (eq_sub_of_add_eq' hx_eq ▸ U.sub_mem hx hx₁_U) hx₂_W
    have hx_mem : x ∈ Submodule.map U.subtype (Submodule.span F (Set.range v)) := by
      rw [Submodule.map_span, ← Set.range_comp, hv, Set.range_comp, hg_range,
        ← hx_eq, hx₂_zero, add_zero]
      exact hx₁_span
    obtain ⟨y, hy, hyx⟩ := hx_mem
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  exact Module.Basis.mk hli hspan

private theorem adaptedBasis_exteriorPower_mem_posEigenspace [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s))
    {α : V} (hα : IsReflectionVector s α) (d : ℕ)
    (S : Set.powersetCard (Fin (m + 1)) d) (h0 : (0 : Fin (m + 1)) ∉ S.val) :
    (adaptedBasisOfHyperplane hs bH hα).exteriorPower d S ∈ posEigenspace s d := by
  have hmem : S ∈ Set.range (toPosSubset (m := m) (d := d)) := by
    rw [range_toPosSubset]
    exact h0
  obtain ⟨T, rfl⟩ := hmem
  rw [adaptedBasis_exteriorPower_toPosSubset hs bH hα d T]
  exact map_subtype_mem_posEigenspace d (bH.exteriorPower d T)

/-- Given a basis `bH` of the reflection hyperplane `H_s` of a generalized reflection `s`, the
wedge products `v_{i_1} ∧ ... ∧ v_{i_d}` (`i_1 < ... < i_d`) form a basis of `V_{d,s}^+`. -/
noncomputable def posEigenspaceBasis [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s)) (d : ℕ) :
    Module.Basis (Set.powersetCard (Fin m) d) F (posEigenspace s d) :=
  let α := (exists_reflectionVector hs).choose
  let hα := (exists_reflectionVector hs).choose_spec
  let hspec := (exists_reflectionEigenvalue hs).choose_spec
  basisOfDisjointPartition
    (disjoint_posEigenspace_negEigenspace hspec.1 d)
    ((adaptedBasisOfHyperplane hs bH hα).exteriorPower d)
    (fun S ↦ (0 : Fin (m + 1)) ∉ S.val)
    (fun S h0 ↦ adaptedBasis_exteriorPower_mem_posEigenspace hs bH hα d S h0)
    (fun S h0 ↦ basis_exteriorPower_mem_negEigenspace (adaptedBasisOfHyperplane hs bH hα) hs hα
      (hspec.2.2 α hα) (adaptedBasisOfHyperplane_zero hs bH hα) d S (not_not.mp h0))
    toPosSubset_injective
    (range_toPosSubset m d)
    (fun T ↦ ⟨_root_.exteriorPower.map d (reflectionHyperplane s).subtype (bH.exteriorPower d T),
      map_subtype_mem_posEigenspace d (bH.exteriorPower d T)⟩)
    (funext fun T ↦ (adaptedBasis_exteriorPower_toPosSubset hs bH hα d T).symm)

/-- Coercion of a basis vector of `posEigenspaceBasis` into `⋀[F]^d V`. -/
@[simp]
theorem coe_posEigenspaceBasis_apply [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s)) (d : ℕ)
    (T : Set.powersetCard (Fin m) d) :
    (posEigenspaceBasis hs bH d T : ⋀[F]^d V) =
      _root_.exteriorPower.map d (reflectionHyperplane s).subtype (bH.exteriorPower d T) := by
  simp [posEigenspaceBasis, basisOfDisjointPartition]

/-- Given a basis `bH` of `H_s` and a reflection vector `α` of `s` with eigenvalue `lam`, the
wedge products `α ∧ v_{i_1} ∧ ... ∧ v_{i_d}` (`i_1 < ... < i_d`) form a basis of `V_{d+1,s}^-`. -/
noncomputable def negEigenspaceBasis [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s))
    {α : V} (hα : IsReflectionVector s α) {lam : F} (hlam : s α = lam • α) (d : ℕ) :
    Module.Basis (Set.powersetCard (Fin m) d) F (negEigenspace s lam (d + 1)) :=
  have hlam1 : lam ≠ 1 := by
    obtain ⟨lam', hlam1', -, hall⟩ := exists_reflectionEigenvalue hs
    have hlam_eq : lam = lam' := smul_left_injective F hα.2 (hlam.symm.trans (hall α hα))
    exact hlam_eq ▸ hlam1'
  basisOfDisjointPartition
    (disjoint_posEigenspace_negEigenspace hlam1 (d + 1)).symm
    ((adaptedBasisOfHyperplane hs bH hα).exteriorPower (d + 1))
    (fun S ↦ (0 : Fin (m + 1)) ∈ S.val)
    (fun S h0 ↦ basis_exteriorPower_mem_negEigenspace (adaptedBasisOfHyperplane hs bH hα) hs hα
      hlam (adaptedBasisOfHyperplane_zero hs bH hα) (d + 1) S h0)
    (fun S h0 ↦ adaptedBasis_exteriorPower_mem_posEigenspace hs bH hα (d + 1) S h0)
    toNegSubset_injective
    (range_toNegSubset m d)
    (fun T ↦ ⟨TauCeti.ExteriorAlgebra.wedgeLeft α d
        (_root_.exteriorPower.map d (reflectionHyperplane s).subtype (bH.exteriorPower d T)), by
      rw [← adaptedBasis_exteriorPower_toNegSubset hs bH hα d T]
      exact basis_exteriorPower_mem_negEigenspace (adaptedBasisOfHyperplane hs bH hα) hs hα hlam
        (adaptedBasisOfHyperplane_zero hs bH hα) (d + 1) (toNegSubset T)
        (mem_toNegSubset_zero T)⟩)
    (funext fun T ↦ (adaptedBasis_exteriorPower_toNegSubset hs bH hα d T).symm)

/-- Coercion of a basis vector of `negEigenspaceBasis` into `⋀[F]^(d + 1) V`. -/
@[simp]
theorem coe_negEigenspaceBasis_apply [FiniteDimensional F V] {m : ℕ}
    {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (bH : Module.Basis (Fin m) F (reflectionHyperplane s))
    {α : V} (hα : IsReflectionVector s α) {lam : F} (hlam : s α = lam • α) (d : ℕ)
    (T : Set.powersetCard (Fin m) d) :
    (negEigenspaceBasis hs bH hα hlam d T : ⋀[F]^(d + 1) V) =
      TauCeti.ExteriorAlgebra.wedgeLeft α d
        (_root_.exteriorPower.map d (reflectionHyperplane s).subtype (bH.exteriorPower d T)) := by
  simp [negEigenspaceBasis, basisOfDisjointPartition]

/-- For a generalized reflection `s` on a finite-dimensional vector space `V` with reflection
vector `α` and eigenvalue `lam`, `⋀[F]^d V` splits as `V_{d,s}^+ ⊕ V_{d,s}^-`. -/
theorem isCompl_posEigenspace_negEigenspace [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α)
    {lam : F} (hlam : s α = lam • α) (d : ℕ) :
    IsCompl (posEigenspace s d) (negEigenspace s lam d) := by
  obtain ⟨lam', hlam1, -, hall⟩ := exists_reflectionEigenvalue hs
  have hlam_eq : lam = lam' := smul_left_injective F hα.2 (hlam.symm.trans (hall α hα))
  let bH := Module.finBasis F (reflectionHyperplane s)
  let b := adaptedBasisOfHyperplane hs bH hα
  let eb := b.exteriorPower d
  refine ⟨disjoint_posEigenspace_negEigenspace (hlam_eq ▸ hlam1) d, ?_⟩
  rw [codisjoint_iff, eq_top_iff, ← eb.span_eq, Submodule.span_le]
  rintro _ ⟨S, rfl⟩
  by_cases h0 : (0 : Fin _) ∈ S.val
  · exact Submodule.mem_sup_right
      (basis_exteriorPower_mem_negEigenspace b hs hα hlam
        (adaptedBasisOfHyperplane_zero hs bH hα) d S h0)
  · exact Submodule.mem_sup_left
      (adaptedBasis_exteriorPower_mem_posEigenspace hs bH hα d S h0)

/-- The `1`-eigenspace `V_{d,s}^+` has dimension `Nat.choose (Module.finrank F V - 1) d`. -/
theorem finrank_posEigenspace [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) (d : ℕ) :
    Module.finrank F (posEigenspace s d) = Nat.choose (Module.finrank F V - 1) d := by
  let bH := Module.finBasis F (reflectionHyperplane s)
  rw [Module.finrank_eq_card_basis (posEigenspaceBasis hs bH d), card_powersetCard_fin]
  have h1 := finrank_reflectionHyperplane_add_one hs
  have hsub : Module.finrank F (reflectionHyperplane s) = Module.finrank F V - 1 := by omega
  rw [hsub]

/-- The `lam`-eigenspace `V_{d,s}^-` has dimension `0` for `d = 0` and
`Nat.choose (Module.finrank F V - 1) (d - 1)` for `d ≥ 1`. -/
theorem finrank_negEigenspace [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α)
    {lam : F} (hlam : s α = lam • α) (d : ℕ) :
    Module.finrank F (negEigenspace s lam d) =
      if d = 0 then 0 else Nat.choose (Module.finrank F V - 1) (d - 1) := by
  cases d with
  | zero =>
    obtain ⟨lam', hlam1, -, hall⟩ := exists_reflectionEigenvalue hs
    have hlam_eq : lam = lam' := smul_left_injective F hα.2 (hlam.symm.trans (hall α hα))
    simp [negEigenspace_zero (hlam_eq ▸ hlam1)]
  | succ d' =>
    let bH := Module.finBasis F (reflectionHyperplane s)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Module.finrank_eq_card_basis (negEigenspaceBasis hs bH hα hlam d'), card_powersetCard_fin]
    have h1 := finrank_reflectionHyperplane_add_one hs
    have hsub : Module.finrank F (reflectionHyperplane s) = Module.finrank F V - 1 := by omega
    rw [hsub]

/-- The `1`-eigenspace `V_{d,s}^+` equals the natural image of `⋀[F]^d H_s` in `⋀[F]^d V`. -/
theorem posEigenspace_eq_range_exteriorPower_subtype [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) (d : ℕ) :
    posEigenspace s d =
      LinearMap.range (_root_.exteriorPower.map d (reflectionHyperplane s).subtype) := by
  let bH := Module.finBasis F (reflectionHyperplane s)
  let bas := posEigenspaceBasis hs bH d
  calc
    posEigenspace s d
      = Submodule.map (posEigenspace s d).subtype ⊤ := by simp
    _ = Submodule.map (posEigenspace s d).subtype (Submodule.span F (Set.range bas)) := by
          rw [bas.span_eq]
    _ = Submodule.span F (Set.range (fun T ↦ (bas T : ⋀[F]^d V))) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
    _ = Submodule.span F
          (Set.range (fun T ↦ _root_.exteriorPower.map d (reflectionHyperplane s).subtype
            (bH.exteriorPower d T))) := by
          simp only [bas, coe_posEigenspaceBasis_apply]
    _ = Submodule.map (_root_.exteriorPower.map d (reflectionHyperplane s).subtype)
          (Submodule.span F (Set.range (bH.exteriorPower d))) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
    _ = LinearMap.range (_root_.exteriorPower.map d (reflectionHyperplane s).subtype) := by
          rw [(bH.exteriorPower d).span_eq, Submodule.map_top]

/-- Extending a reflection vector `α` arbitrarily to a basis `b` of `V` with `b 0 = α`, the basis
vectors `b.exteriorPower d S` indexed by `d`-element subsets `S` containing `0` form a basis of
`V_{d,s}^-`. -/
noncomputable def negEigenspaceBasisOfExtend [FiniteDimensional F V] {m : ℕ}
    (b : Module.Basis (Fin (m + 1)) F V) {s : Module.End F V} (hs : IsGeneralizedReflection s)
    {α : V} (hα : IsReflectionVector s α) {lam : F} (hlam : s α = lam • α)
    (hb0 : b 0 = α) (d : ℕ) :
    Module.Basis {S : Set.powersetCard (Fin (m + 1)) d // (0 : Fin (m + 1)) ∈ S.val} F
      (negEigenspace s lam d) := by
  let eb := b.exteriorPower d
  let v : {S : Set.powersetCard (Fin (m + 1)) d // (0 : Fin (m + 1)) ∈ S.val} →
      negEigenspace s lam d :=
    fun S ↦ ⟨eb S.1, basis_exteriorPower_mem_negEigenspace b hs hα hlam hb0 d S.1 S.2⟩
  have hli : LinearIndependent F v :=
    (eb.linearIndependent.comp Subtype.val Subtype.val_injective).of_comp
      (negEigenspace s lam d).subtype
  have hcard :
      Fintype.card {S : Set.powersetCard (Fin (m + 1)) d // (0 : Fin (m + 1)) ∈ S.val} =
        Module.finrank F (negEigenspace s lam d) := by
    have hdimV : Module.finrank F V = m + 1 := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    rw [finrank_negEigenspace hs hα hlam d, hdimV]
    cases d with
    | zero =>
      simp only [↓reduceIte, Fintype.card_eq_zero_iff]
      refine ⟨fun S ↦ ?_⟩
      have hemp : S.1.val = ∅ := Finset.card_eq_zero.mp S.1.property
      simpa [hemp] using S.2
    | succ d' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [← Fintype.card_congr (toNegSubsetEquiv m d'), card_powersetCard_fin]
  exact Module.Basis.mk hli
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hcard)).ge

/-- Coercion of a basis vector of `negEigenspaceBasisOfExtend` into `⋀[F]^d V`. -/
@[simp]
theorem coe_negEigenspaceBasisOfExtend_apply [FiniteDimensional F V] {m : ℕ}
    (b : Module.Basis (Fin (m + 1)) F V) {s : Module.End F V} (hs : IsGeneralizedReflection s)
    {α : V} (hα : IsReflectionVector s α) {lam : F} (hlam : s α = lam • α)
    (hb0 : b 0 = α) (d : ℕ)
    (S : {S : Set.powersetCard (Fin (m + 1)) d // (0 : Fin (m + 1)) ∈ S.val}) :
    (negEigenspaceBasisOfExtend b hs hα hlam hb0 d S : ⋀[F]^d V) = b.exteriorPower d S.1 := by
  simp [negEigenspaceBasisOfExtend]

end ReflectionEigenspaces

section SubspaceIntersection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- For a basis `b` of `V` indexed by `ι` and any family of index subsets `B : κ → Set ι`, the
intersection of the subspaces spanned by `b '' B i` equals the span of `b '' (⋂ i, B i)`. -/
theorem iInf_span_image_basis_eq {ι κ : Type*} (b : Module.Basis ι F V) (B : κ → Set ι) :
    (⨅ i : κ, Submodule.span F (b '' B i)) = Submodule.span F (b '' (⋂ i : κ, B i)) := by
  refine le_antisymm ?_
    (le_iInf fun i ↦ Submodule.span_mono (Set.image_mono (Set.iInter_subset B i)))
  intro v hv
  rw [Submodule.mem_iInf] at hv
  rw [b.mem_span_image]
  intro x hx
  rw [Set.mem_iInter]
  intro i
  have hvi : v ∈ Submodule.span F (b '' B i) := hv i
  rw [b.mem_span_image] at hvi
  exact hvi hx

end SubspaceIntersection

end Papers.arxiv_2306_16946
