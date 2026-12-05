module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Counting.ExactClass
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.DistLangBridge
public import Papers.arxiv_2309_00991.StrongMinimality
public import Papers.arxiv_2309_00991.ForestUltraproducts
public import Papers.arxiv_2309_00991.DefinableCounting
public import Papers.arxiv_2309_00991.StabilityRanks

import PaperLib.Combinatorics.SimpleGraph.AvoidBranchSphere
import PaperLib.ModelTheory.Classification.Forking
import PaperLib.ModelTheory.Stability.DefinableClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_00991.SteinerInvariants

/-!
# Asymptotic Classes Dichotomy (`arXiv:2309.00991v1`, Section 5)

Formalization of the asymptotic-classes dichotomy in Section 5 (`main.tex` `L1160`) of
Darío García & Melissa Robles, *"Pseudofiniteness and measurability of the everywhere infinite
forest"*, *Journal of Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`),
verified under standard Lean axioms:

* `IsNDimAsymptoticClass`: definition and unfolding APIs (`isNDimAsymptoticClass_def`,
  `isNDimAsymptoticClass_iff`).
* **Macpherson–Steinhorn Lemma 2.5**:
  `bounded_deg_ultraproduct_isStronglyMinimal`,
  `isOneDimAsymptoticClass_of_forall_ultraproduct_isStronglyMinimal`,
  `isOneDimAsymptoticClass_of_bounded_deg`.
* **Elwes Corollary 2.8 and unbounded-degree failure**:
  `not_suRankGe_succ_of_isNDimAsymptoticClass`,
  `suRankGe_avoidBranchSphere_T_infty`,
  `not_isNDimAsymptoticClass_of_unbounded_deg`.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §5 (`L1158–1161`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter

/-! ## Section 1: Asymptotic Classes Dichotomy -/

section AsymptoticClasses

/-- An indexed family `M : I → Type*` of finite `L`-structures is an **$N$-dimensional
asymptotic class** (`1 ≤ N`) if every `1`-object-variable formula `φ(x; ȳ)` admits finitely many
pairs `(d j, μ j)` (`d j ≤ N`, integer `μ j` when `d j = 0`, positive `μ j` when `0 < d j`) and
definable parameter partition formulas `ψ j(ȳ)` such that for every `ε > 0` and sufficiently
large `|M i|`, `|φ(M i, a)| = μ j` when `d j = 0` and
`||φ(M i, a)| - μ j * |M i|^(d j / N)| < ε * |M i|^(d j / N)` when `0 < d j`. -/
def IsNDimAsymptoticClass {I : Type*} (L : Language.{0, 0}) (M : I → Type*)
    [∀ i, Fintype (M i)] [∀ i, L.Structure (M i)] (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)),
    ∃ (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → ℝ) (ψ : Fin k → L.Formula (Fin m)),
      (∀ j, d j ≤ N) ∧ (∀ j, d j = 0 → ∃ c : ℕ, μ j = c) ∧
      (∀ j, 0 < d j → 0 < μ j) ∧
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ i : I, M₀ ≤ Fintype.card (M i) →
        (∀ a : Fin m → M i, ∃! j : Fin k, (ψ j).Realize a) ∧
        ∀ (a : Fin m → M i) (j : Fin k), (ψ j).Realize a →
          if d j = 0 then (fiberCard (M := M i) φ a : ℝ) = μ j
          else |(fiberCard (M := M i) φ a : ℝ) -
              μ j * (Fintype.card (M i) : ℝ) ^ ((d j : ℝ) / (N : ℝ))| <
            ε * (Fintype.card (M i) : ℝ) ^ ((d j : ℝ) / (N : ℝ))

/-- Definitional unfolding of `IsNDimAsymptoticClass`. -/
theorem isNDimAsymptoticClass_def {I : Type*} (L : Language.{0, 0}) (M : I → Type*)
    [∀ i, Fintype (M i)] [∀ i, L.Structure (M i)] (N : ℕ) :
    IsNDimAsymptoticClass L M N = (1 ≤ N ∧ ∀ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)),
      ∃ (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → ℝ) (ψ : Fin k → L.Formula (Fin m)),
        (∀ j, d j ≤ N) ∧ (∀ j, d j = 0 → ∃ c : ℕ, μ j = c) ∧ (∀ j, 0 < d j → 0 < μ j) ∧
        ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ i : I, M₀ ≤ Fintype.card (M i) →
          (∀ a : Fin m → M i, ∃! j : Fin k, (ψ j).Realize a) ∧
          ∀ (a : Fin m → M i) (j : Fin k), (ψ j).Realize a →
            if d j = 0 then (fiberCard (M := M i) φ a : ℝ) = μ j
            else |(fiberCard (M := M i) φ a : ℝ) -
                μ j * (Fintype.card (M i) : ℝ) ^ ((d j : ℝ) / (N : ℝ))| <
              ε * (Fintype.card (M i) : ℝ) ^ ((d j : ℝ) / (N : ℝ))) := by rfl

/-- Propositional unfolding of `IsNDimAsymptoticClass`. -/
theorem isNDimAsymptoticClass_iff {I : Type*} {L : Language.{0, 0}} {M : I → Type*}
    [∀ i, Fintype (M i)] [∀ i, L.Structure (M i)] {N : ℕ} :
    IsNDimAsymptoticClass L M N ↔ 1 ≤ N ∧ ∀ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)),
      ∃ (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → ℝ) (ψ : Fin k → L.Formula (Fin m)),
        (∀ j, d j ≤ N) ∧ (∀ j, d j = 0 → ∃ c : ℕ, μ j = c) ∧ (∀ j, 0 < d j → 0 < μ j) ∧
        ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ i : I, M₀ ≤ Fintype.card (M i) →
          (∀ a : Fin m → M i, ∃! j : Fin k, (ψ j).Realize a) ∧
          ∀ (a : Fin m → M i) (j : Fin k), (ψ j).Realize a →
            if d j = 0 then (fiberCard (M := M i) φ a : ℝ) = μ j
            else |(fiberCard (M := M i) φ a : ℝ) -
                μ j * (Fintype.card (M i) : ℝ) ^ ((d j : ℝ) / (N : ℝ))| <
              ε * (Fintype.card (M i) : ℝ) ^ ((d j : ℝ) / (N : ℝ)) := by exact Iff.rfl

private lemma realize_cardAtLeastSentence_local (L : Language) {W : Type*} [Fintype W]
    [L.Structure W] {N : ℕ} (hN : N ≤ Fintype.card W) : W ⊨ cardAtLeastSentence L N := by
  rw [realize_cardAtLeastSentence]; let e := Fintype.equivFin W
  exact ⟨fun i ↦ e.symm (Fin.castLE hN i), e.symm.injective.comp (Fin.castLE_injective hN)⟩

private lemma realize_degExactSentence_local {W : Type*} (G : SimpleGraph W)
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    @Sentence.Realize _ W G.structure (degExactSentence r) := by
  classical
  rw [realize_degExactSentence]; intro x
  let e := Fintype.equivFinOfCardEq (by rw [G.card_neighborSet_eq_degree, hreg x])
  exact ⟨fun i ↦ (e.symm i).1, Subtype.val_injective.comp e.symm.injective,
    fun i ↦ (e.symm i).2, fun z hz ↦ ⟨e ⟨z, hz⟩, by simp⟩⟩

/-- **Bounded-degree high-girth ultraproduct strong minimality**: every non-principal ultraproduct
of a bounded-degree (`d k ≤ N`), diverging-cardinality, diverging-girth family of finite regular
graphs models `T_reg_inf r` for some `r ≤ N` and is strongly minimal in `Language.graph`. -/
theorem bounded_deg_ultraproduct_isStronglyMinimal {V : ℕ → Type*} [∀ k, Fintype (V k)]
    [∀ k, Nonempty (V k)] (H : ∀ k, SimpleGraph (V k)) [∀ k, (H k).LocallyFinite]
    {d : ℕ → ℕ} (hreg : ∀ k, (H k).IsRegularOfDegree (d k)) (hd : ∃ N : ℕ, ∀ k, d k ≤ N)
    (hcard : ∀ M₀ : ℕ, ∀ᶠ k in Filter.cofinite, M₀ ≤ Fintype.card (V k))
    (hg : ∀ G₀ : ℕ, ∀ᶠ k in Filter.cofinite, (G₀ : ℕ∞) ≤ (H k).egirth)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    ∃ r ≤ hd.choose,
      @Theory.Model Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure (T_reg_inf r) ∧
      @Language.IsStronglyMinimal Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure := by
  obtain ⟨r, hr_ev⟩ : ∃ r : Fin (hd.choose + 1), ∀ᶠ k in (U : Filter ℕ), d k = r.1 := by
    by_contra! hnot; obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr hnot).exists
    exact hk ⟨d k, Nat.lt_succ_of_le (hd.choose_spec k)⟩ rfl
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  have hmod : @Theory.Model Language.graph ((U : Filter ℕ).Product V)
      (ultraproductGraph H U).structure (T_reg_inf r.1) := by
    rw [structure_ultraproductGraph H U, T_reg_inf_def, T_reg_def,
      Theory.model_union_iff, Theory.model_union_iff, Theory.model_union_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [← structure_ultraproductGraph H U]; exact simpleGraph_model (ultraproductGraph H U)
    · rw [Theory.model_singleton_iff, Ultraproduct.sentence_realize]
      exact hr_ev.mono fun k hk ↦ realize_degExactSentence_local (H k) (hk ▸ hreg k)
    · rw [Theory.model_iff]; rintro _ ⟨n, rfl⟩
      exact (isAcyclic_ultraproductGraph_of_eventually_egirth H U (fun G₀ ↦ hU (hg G₀))).1 n
    · rw [Theory.model_iff]; rintro _ ⟨M₀, rfl⟩; rw [Ultraproduct.sentence_realize]
      exact Filter.Eventually.mono (hU (hcard M₀)) fun k hk ↦
        realize_cardAtLeastSentence_local Language.graph hk
  exact ⟨r.1, Nat.le_of_lt_succ r.2, hmod,
    @isStronglyMinimal_T_reg_inf ((U : Filter ℕ).Product V) r.1
      (ultraproductGraph H U).structure hmod⟩

private lemma fiberCard_add_not {L : Language.{0, 0}} {W : Type*} [Fintype W] [L.Structure W]
    {m : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → W) :
    fiberCard (M := W) φ a + fiberCard (M := W) φ.not a = Fintype.card W := by
  have hsum := fiberCard_top_sum_partition ![φ, φ.not] a fun x ↦ by
    by_cases hx : φ.Realize (Sum.elim x a)
    · exact ⟨0, hx, fun j hj ↦ by fin_cases j <;> [rfl; exact False.elim (hj hx)]⟩
    · exact ⟨1, hx, fun j hj ↦ by fin_cases j <;> [exact False.elim (hx hj); rfl]⟩
  simp only [Nat.card_eq_fintype_card, pow_one, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
  exact hsum.symm

private lemma realize_fiberCardLeFormula_swap_iff {L : Language.{0, 0}} {W : Type*} [Finite W]
    [L.Structure W] {m K : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → W) :
    (fiberCardLeFormula (φ.relabel Sum.swap) K).Realize a ↔ fiberCard (M := W) φ a ≤ K := by
  classical
  let _ := Fintype.ofFinite W
  rw [realize_fiberCardLeFormula_iff_encard_le, fiberCard_def]
  set S := {y : W | (φ.relabel Sum.swap).Realize (Sum.elim a fun _ ↦ y)}
  have hfin : S.Finite := Set.toFinite S
  have hsw : ∀ (y : W) (f : Fin 1 → W), (∀ i, f i = y) →
      Sum.elim a (fun _ ↦ y) ∘ Sum.swap = Sum.elim f a := fun y f hf ↦ by
    ext (i | _); exacts [(hf i).symm, rfl]
  have hcard : hfin.toFinset.card = Nat.card {x : Fin 1 → W | φ.Realize (Sum.elim x a)} := by
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y, by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Formula.realize_relabel,
            hsw y (fun _ ↦ y) (fun _ ↦ rfl)] at hy; exact hy⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨f 0, by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Formula.realize_relabel,
            hsw (f 0) f (fun i ↦ congrArg f (Fin.eq_zero i))]; exact hf⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]) }
  rw [hfin.encard_eq_coe_toFinset_card, hcard, Nat.cast_le]

private lemma realize_strongMinSentence_iff {L : Language.{0, 0}} {P : Type*} [L.Structure P]
    {m K : ℕ} (φ_sw : L.Formula (Fin m ⊕ Fin 1)) :
    P ⊨ Formula.iAlls (Fin m)
        ((fiberCardLeFormula φ_sw K ⊔ fiberCardLeFormula φ_sw.not K).relabel Sum.inr) ↔
      ∀ u : Fin m → P,
        (fiberCardLeFormula φ_sw K).Realize u ∨ (fiberCardLeFormula φ_sw.not K).Realize u := by
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel, Formula.realize_sup]
  exact forall_congr' fun _ ↦ Iff.rfl

private lemma realize_strongMinSentence_mono {L : Language.{0, 0}} {P : Type*} [L.Structure P]
    {m K K' : ℕ} (hKK' : K ≤ K') (φ_sw : L.Formula (Fin m ⊕ Fin 1))
    (h : P ⊨ Formula.iAlls (Fin m)
      ((fiberCardLeFormula φ_sw K ⊔ fiberCardLeFormula φ_sw.not K).relabel Sum.inr)) :
    P ⊨ Formula.iAlls (Fin m)
      ((fiberCardLeFormula φ_sw K' ⊔ fiberCardLeFormula φ_sw.not K').relabel Sum.inr) := by
  rw [realize_strongMinSentence_iff] at h ⊢
  intro u; have hle : (K : ℕ∞) ≤ K' := Nat.cast_le.mpr hKK'
  exact (h u).imp
    (fun h1 ↦ (realize_fiberCardLeFormula_iff_encard_le _ _ _).mpr
      (((realize_fiberCardLeFormula_iff_encard_le _ _ _).mp h1).trans hle))
    (fun h2 ↦ (realize_fiberCardLeFormula_iff_encard_le _ _ _).mpr
      (((realize_fiberCardLeFormula_iff_encard_le _ _ _).mp h2).trans hle))

/-- **Macpherson–Steinhorn (Lemma 2.5)**: if every non-principal ultraproduct of a family of
nonempty finite `L`-structures `V : ℕ → Type*` is strongly minimal, then `V` is a
`1`-dimensional asymptotic class. -/
theorem isOneDimAsymptoticClass_of_forall_ultraproduct_isStronglyMinimal {V : ℕ → Type*}
    [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)] {L : Language.{0, 0}} [∀ k, L.Structure (V k)]
    (hsm : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
      L.IsStronglyMinimal ((U : Filter ℕ).Product V)) :
    IsNDimAsymptoticClass L V 1 := by
  classical
  refine ⟨le_rfl, fun m φ ↦ ?_⟩
  let φ_sw : L.Formula (Fin m ⊕ Fin 1) := φ.relabel Sum.swap
  let σ : ℕ → L.Sentence := fun K ↦ Formula.iAlls (Fin m)
    ((fiberCardLeFormula φ_sw K ⊔ fiberCardLeFormula φ_sw.not K).relabel Sum.inr)
  let S : ℕ → Set ℕ := fun K ↦ {k : ℕ | ¬ (V k ⊨ σ K)}
  have hS_anti : Antitone S := fun _ _ hKK' _ hk hs ↦
    hk (realize_strongMinSentence_mono hKK' φ_sw hs)
  obtain ⟨K, hS_fin⟩ : ∃ K : ℕ, (S K).Finite := by
    by_contra! hinf
    let F : Filter ℕ := Filter.cofinite ⊓ ⨅ K : ℕ, Filter.principal (S K)
    have hdir : Directed (· ≥ ·) (fun K : ℕ ↦ Filter.principal (S K)) := fun K₁ K₂ ↦
      ⟨max K₁ K₂, Filter.principal_mono.mpr (hS_anti (le_max_left K₁ K₂)),
        Filter.principal_mono.mpr (hS_anti (le_max_right K₁ K₂))⟩
    have hneF : F.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_inf_iff.mp (hbot ▸ Filter.empty_mem_iff_bot.mpr rfl)
      obtain ⟨K, hKB⟩ := (Filter.mem_iInf_of_directed hdir B).mp hB
      exact hinf K ((Filter.mem_cofinite.mp hA).subset fun k hk hAk ↦ by
        have hk' : k ∈ A ∩ B := ⟨hAk, hKB hk⟩; rwa [← hAB] at hk')
    let U := Ultrafilter.of F
    obtain ⟨_, hsmU⟩ := isStronglyMinimal_iff_fiberCardLeFormula.mp
      (hsm U ((Ultrafilter.of_le F).trans inf_le_left))
    obtain ⟨K, hK⟩ := hsmU m φ_sw
    have hKU : ∀ᶠ k in (U : Filter ℕ), V k ⊨ σ K :=
      (Ultraproduct.sentence_realize (σ K)).mp ((realize_strongMinSentence_iff φ_sw).mpr hK)
    exact (U.compl_mem_iff_notMem.mp ((Ultrafilter.of_le F)
      (Filter.mem_inf_of_right (Filter.mem_iInf_of_mem K (Filter.mem_principal_self _))))) hKU
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Nat.cofinite_eq_atTop ▸ Filter.mem_cofinite.mpr hS_fin)
  let d : Fin (K + 2) → ℕ := fun j ↦ if j.1 ≤ K then 0 else 1
  let μ : Fin (K + 2) → ℝ := fun j ↦ if j.1 ≤ K then (j.1 : ℝ) else 1
  let ψ : Fin (K + 2) → L.Formula (Fin m) := fun j ↦ if j.1 ≤ K then cardExactFormula φ j.1
    else Formula.iInf fun r : Fin (K + 1) ↦ (cardExactFormula φ r.1).not
  refine ⟨K + 2, d, μ, ψ, fun j ↦ by dsimp [d]; split_ifs <;> omega,
    fun j hj ↦ by
      by_cases hjK : j.1 ≤ K
      · simp [μ, hjK]
      · simp [d, hjK] at hj,
    fun j hj ↦ by
      by_cases hjK : j.1 ≤ K
      · simp [d, hjK] at hj
      · simp [μ, hjK],
    fun ε hε ↦ ?_⟩
  let C := (Finset.range N₀).sup fun k ↦ Fintype.card (V k)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((K : ℝ) / ε)
  refine ⟨max (max (C + 1) (2 * K + 1)) M₁, fun k hk ↦ ?_⟩
  have hkN₀ : N₀ ≤ k := by
    by_contra hlt
    have hleC : Fintype.card (V k) ≤ C := Finset.le_sup (f := fun i ↦ Fintype.card (V i))
      (Finset.mem_range.mpr (Nat.not_le.mp hlt))
    omega
  have hcard_le_or : ∀ a : Fin m → V k,
      fiberCard (M := V k) φ a ≤ K ∨ fiberCard (M := V k) φ.not a ≤ K := fun a ↦
    ((realize_strongMinSentence_iff φ_sw).mp (hN₀ k hkN₀) a).elim
      (fun h1 ↦ Or.inl ((realize_fiberCardLeFormula_swap_iff φ a).mp h1))
      (fun h2 ↦ Or.inr ((realize_fiberCardLeFormula_swap_iff φ.not a).mp
        (by change (fiberCardLeFormula (φ.not.relabel Sum.swap) K).Realize a at h2; exact h2)))
  refine ⟨fun a ↦ ?_, fun a j hj ↦ ?_⟩
  · by_cases hle : fiberCard (M := V k) φ a ≤ K
    · refine ⟨⟨fiberCard (M := V k) φ a, by omega⟩, by
        simp [ψ, hle, realize_cardExactFormula_iff_of_finite], fun j hj ↦ ?_⟩
      by_cases hjK : j.1 ≤ K
      · simp only [ψ, hjK, ↓reduceIte] at hj; exact Fin.ext (realize_cardExactFormula_imp hj).symm
      · simp only [ψ, hjK, ↓reduceIte, Formula.realize_iInf, Formula.realize_not,
          realize_cardExactFormula_iff_of_finite] at hj
        exact False.elim (hj ⟨fiberCard (M := V k) φ a, Nat.lt_succ_of_le hle⟩ rfl)
    · refine ⟨Fin.last (K + 1), by simp [ψ, realize_cardExactFormula_iff_of_finite]; omega,
        fun j hj ↦ ?_⟩
      by_cases hjK : j.1 ≤ K
      · simp only [ψ, hjK, ↓reduceIte, realize_cardExactFormula_iff_of_finite] at hj; omega
      · exact Fin.ext (by simp only [Fin.val_last]; omega)
  · by_cases hjK : j.1 ≤ K
    · simp only [d, μ, ψ, hjK, ↓reduceIte] at hj ⊢; exact_mod_cast realize_cardExactFormula_imp hj
    · simp only [d, μ, ψ, hjK, ↓reduceIte, Nat.cast_one, one_ne_zero, one_mul, div_one,
        Real.rpow_one, Formula.realize_iInf, Formula.realize_not,
        realize_cardExactFormula_iff_of_finite] at hj ⊢
      have hgt : K < fiberCard (M := V k) φ a := by
        by_contra! hle; exact hj ⟨fiberCard (M := V k) φ a, Nat.lt_succ_of_le hle⟩ rfl
      have hnot_le := (hcard_le_or a).resolve_left (not_le.mpr hgt)
      have hs : (fiberCard (M := V k) φ a : ℝ) + fiberCard (M := V k) φ.not a =
          Fintype.card (V k) := by exact_mod_cast fiberCard_add_not φ a
      rw [show (fiberCard (M := V k) φ a : ℝ) - Fintype.card (V k) =
          -(fiberCard (M := V k) φ.not a : ℝ) by linarith, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
      have hkM₁ : (M₁ : ℝ) ≤ Fintype.card (V k) := by
        exact_mod_cast le_trans (le_max_right _ M₁) hk
      exact lt_of_le_of_lt (Nat.cast_le.mpr hnot_le)
        (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp (lt_of_lt_of_le hM₁ hkM₁))

/-- Any family of bounded-degree regular graphs with diverging vertex counts and diverging girth
forms a `1`-dimensional asymptotic class in `Language.graph`. -/
theorem isOneDimAsymptoticClass_of_bounded_deg {V : ℕ → Type*} [∀ k, Fintype (V k)]
    [∀ k, Nonempty (V k)] (H : ∀ k, SimpleGraph (V k)) [∀ k, (H k).LocallyFinite]
    {d : ℕ → ℕ} (hreg : ∀ k, (H k).IsRegularOfDegree (d k)) (hd : ∃ N : ℕ, ∀ k, d k ≤ N)
    (hcard : ∀ M₀ : ℕ, ∀ᶠ k in Filter.cofinite, M₀ ≤ Fintype.card (V k))
    (hg : ∀ G₀ : ℕ, ∀ᶠ k in Filter.cofinite, (G₀ : ℕ∞) ≤ (H k).egirth) :
    let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
    IsNDimAsymptoticClass Language.graph V 1 := by
  intro _
  refine isOneDimAsymptoticClass_of_forall_ultraproduct_isStronglyMinimal fun U hU ↦ ?_
  obtain ⟨_, _, _, hsm⟩ := bounded_deg_ultraproduct_isStronglyMinimal H hreg hd hcard hg U hU
  rwa [← structure_ultraproductGraph H U]

private lemma completeType_exists_realize_of_mem_local {L' : Language} {M : Type*} [Nonempty M]
    [L'.Structure M] {α : Type*} (p : (L'.completeTheory M).CompleteType α)
    {χ : L'.Formula α} (hχ : Formula.equivSentence χ ∈ p) : ∃ a : α → M, χ.Realize a := by
  classical
  obtain ⟨N, aN, haN⟩ := (L'.completeTheory M).exists_modelType_is_realized_in p
  have hN : χ.Realize aN := by
    rwa [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN]
  obtain ⟨v, hv⟩ := (Formula.realize_exClosure χ).mp
    ((realize_iff_of_model_completeTheory M N χ.exClosure).mp ((Formula.realize_exClosure χ).mpr
      ⟨fun x ↦ aN x.1, (BoundedFormula.realize_restrictFreeVar (f := id) aN fun _ ↦ rfl).mpr hN⟩))
  let a : α → M := fun u ↦ if hu : u ∈ χ.freeVarFinset then v ⟨u, hu⟩ else Classical.arbitrary M
  exact ⟨a, (BoundedFormula.realize_restrictFreeVar (f := id) a
    fun ⟨u, hu⟩ ↦ by simp [a, hu]).mp hv⟩

private lemma completeType_inf_mem_local {L' : Language} {M : Type*} [L'.Structure M]
    {α : Type*} (p : (L'.completeTheory M).CompleteType α) {ψ₁ ψ₂ : L'.Formula α}
    (h₁ : Formula.equivSentence ψ₁ ∈ p) (h₂ : Formula.equivSentence ψ₂ ∈ p) :
    Formula.equivSentence (ψ₁ ⊓ ψ₂) ∈ p := by
  obtain ⟨N, aN, haN⟩ := (L'.completeTheory M).exists_modelType_is_realized_in p
  rw [← haN, Theory.CompleteType.formula_mem_typeOf, Formula.realize_inf]
  exact ⟨by rwa [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN],
    by rwa [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN]⟩

private lemma sameTupleTypeOver_sum_const_local {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {γ₀ β : Type*} (c : γ₀ → ↥A) {b₁ b₂ : β → M}
    (htp : L.SameTupleTypeOver A b₁ b₂) :
    L.SameTupleTypeOver A (Sum.elim (Subtype.val ∘ c) b₁) (Sum.elim (Subtype.val ∘ c) b₂) := by
  rw [sameTupleTypeOver_iff]; intro ψ
  let f : ↥A ⊕ (γ₀ ⊕ β) → ↥A ⊕ β := Sum.elim Sum.inl (Sum.elim (fun i ↦ Sum.inl (c i)) Sum.inr)
  let ψ' : L[[A]].Formula β := BoundedFormula.constantsVarsEquiv.symm
    (Formula.relabel f (BoundedFormula.constantsVarsEquiv ψ))
  have hreal : ∀ w : β → M, ψ.Realize (Sum.elim (Subtype.val ∘ c) w) ↔ ψ'.Realize w := fun w ↦ by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.Realize,
      ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [ψ']; rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, ← Formula.Realize,
      Formula.realize_relabel]
    exact Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv ψ))
      (by ext (_ | (_ | _)) <;> rfl))
  exact (hreal b₁).trans ((sameTupleTypeOver_iff.mp htp ψ').trans (hreal b₂).symm)

private lemma realize_lhomWithConstants_formula_local {L : Language.{0, 0}} {M : Type*}
    [L.Structure M] {A : Set M} {β : Type*} (φ : L.Formula β) (w : β → M) :
    ((L.lhomWithConstants ↥A).onFormula φ).Realize w ↔ φ.Realize w := by
  let _ : (constantsOn ↥A).Structure M := constantsOn.structure Subtype.val
  let _ : (L.lhomWithConstants ↥A).IsExpansionOn M := @Language.withConstants_expansion L M _ ↥A _
  exact LHom.realize_onFormula (L.lhomWithConstants ↥A) φ

private lemma exists_formula_param_of_withConstants {L : Language.{0, 0}} {M : Type*}
    [L.Structure M] {B : Set M} (ξ : L[[B]].Formula (Fin 1)) :
    ∃ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)) (c : Fin m → ↥B),
      ∀ x : Fin 1 → M, ξ.Realize x ↔ φ.Realize (Sum.elim x (Subtype.val ∘ c)) := by
  classical
  let ξ' : L.Formula (↥B ⊕ Fin 1) := BoundedFormula.constantsVarsEquiv ξ
  let S : Finset ↥B := ξ'.freeVarFinset.biUnion (Sum.elim ({·}) fun _ ↦ ∅)
  let e : ↥S ≃ Fin S.card := S.equivFin
  let idx : ↥ξ'.freeVarFinset → Fin 1 ⊕ Fin S.card := fun z ↦ match z with
    | ⟨Sum.inl u, hu⟩ =>
      Sum.inr (e ⟨u, Finset.mem_biUnion.mpr ⟨Sum.inl u, hu, Finset.mem_singleton_self u⟩⟩)
    | ⟨Sum.inr v, _⟩ => Sum.inl v
  refine ⟨S.card, ξ'.restrictFreeVar idx, fun s ↦ (e.symm s).1, fun x ↦ ?_⟩
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.Realize]
  exact (BoundedFormula.realize_restrictFreeVar (φ := ξ') (f := idx)
    (v := Sum.elim x (Subtype.val ∘ fun s ↦ (e.symm s).1)) (xs := (default : Fin 0 → M))
    (Sum.elim Subtype.val x) fun z ↦ by
      rcases z with ⟨u | _, _⟩
      · exact congrArg (fun p : ↥S ↦ p.1.1) (e.symm_apply_apply _)
      · rfl).symm

private lemma fiberCard_eq_finset_card {L : Language.{0, 0}} {W : Type*} [Fintype W]
    [L.Structure W] {m : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → W)
    [DecidablePred fun x : Fin 1 → W ↦ φ.Realize (Sum.elim x a)] :
    fiberCard (M := W) φ a =
      (Finset.univ.filter fun x : Fin 1 → W ↦ φ.Realize (Sum.elim x a)).card := by
  rw [fiberCard_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.ext fun x ↦ by simp)

private noncomputable def pairConjFormula {L : Language} {m d_r : ℕ}
    (φ : L.Formula (Fin 1 ⊕ Fin m)) (φ_r : L.Formula (Fin 1 ⊕ Fin d_r)) :
    L.Formula (Fin 1 ⊕ Fin (m + d_r)) :=
  φ.relabel (Sum.map id fun s ↦ finSumFinEquiv (.inl s)) ⊓
    φ_r.relabel (Sum.map id fun t ↦ finSumFinEquiv (.inr t))

private lemma realize_pairConjFormula {L : Language} {W : Type*} [L.Structure W] {m d_r : ℕ}
    (φ : L.Formula (Fin 1 ⊕ Fin m)) (φ_r : L.Formula (Fin 1 ⊕ Fin d_r))
    (x : Fin 1 → W) (u : Fin m → W) (v : Fin d_r → W) :
    (pairConjFormula φ φ_r).Realize (Sum.elim x (Sum.elim u v ∘ finSumFinEquiv.symm)) ↔
      φ.Realize (Sum.elim x u) ∧ φ_r.Realize (Sum.elim x v) := by
  simp only [pairConjFormula, Formula.realize_inf, Formula.realize_relabel]
  exact and_congr (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> simp)))
    (Eq.to_iff (congrArg φ_r.Realize (by ext (_ | _) <;> simp)))

private def IsNDimWitness {I : Type*} (L : Language.{0, 0}) (M : I → Type*)
    [∀ i, Fintype (M i)] [∀ i, L.Structure (M i)] (N m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m))
    (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → ℝ) (ψ : Fin k → L.Formula (Fin m)) : Prop :=
  (∀ j, d j ≤ N) ∧ (∀ j, d j = 0 → ∃ c : ℕ, μ j = c) ∧ (∀ j, 0 < d j → 0 < μ j) ∧
  ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ i : I, M₀ ≤ Fintype.card (M i) →
    (∀ a : Fin m → M i, ∃! j : Fin k, (ψ j).Realize a) ∧
    ∀ (a : Fin m → M i) (j : Fin k), (ψ j).Realize a →
      if d j = 0 then (fiberCard (M := M i) φ a : ℝ) = μ j
      else |(fiberCard (M := M i) φ a : ℝ) -
          μ j * (Fintype.card (M i) : ℝ) ^ ((d j : ℝ) / (N : ℝ))| <
        ε * (Fintype.card (M i) : ℝ) ^ ((d j : ℝ) / (N : ℝ))

private def DimBound {L : Language.{0, 0}} (V : ℕ → Type*) [∀ k, Fintype (V k)]
    [∀ k, L.Structure (V k)] (N : ℕ) (U : Ultrafilter ℕ)
    (A : Set ((U : Filter ℕ).Product V))
    (p : (L[[A]].completeTheory ((U : Filter ℕ).Product V)).CompleteType (Fin 1))
    (d_max : ℕ) : Prop :=
  ∃ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)) (c_b : Fin m → ↥A)
    (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → ℝ) (ψ : Fin k → L.Formula (Fin m)) (j₀ : Fin k),
    IsNDimWitness L V N m φ k d μ ψ ∧ (ψ j₀).Realize (Subtype.val ∘ c_b) ∧ d j₀ ≤ d_max ∧
    ∃ θ : L[[A]].Formula (Fin 1), Formula.equivSentence θ ∈ p ∧
      ∀ x : Fin 1 → (U : Filter ℕ).Product V,
        θ.Realize x ↔ φ.Realize (Sum.elim x (Subtype.val ∘ c_b))

private lemma isNDimWitness_pick {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)]
    {L : Language.{0, 0}} [∀ k, L.Structure (V k)] {N m k : ℕ} {φ : L.Formula (Fin 1 ⊕ Fin m)}
    {d : Fin k → ℕ} {μ : Fin k → ℝ} {ψ : Fin k → L.Formula (Fin m)}
    (hw : IsNDimWitness L V N m φ k d μ ψ)
    (hcard : ∀ M₀ : ℕ, ∀ᶠ i in Filter.cofinite, M₀ ≤ Fintype.card (V i))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (b : Fin m → (U : Filter ℕ).Product V) : ∃ j : Fin k, (ψ j).Realize b := by
  obtain ⟨M₀, hM₀⟩ := hw.2.2.2 1 zero_lt_one
  exact ((ultraproduct_realize_partitionSentence_iff U ψ).mpr
    (Filter.Eventually.mono (hU (hcard M₀)) fun i hi ↦ (hM₀ i hi).1) b).exists

private lemma isNDimWitness_upper {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {L : Language.{0, 0}} [∀ k, L.Structure (V k)] {N m k : ℕ} {φ : L.Formula (Fin 1 ⊕ Fin m)}
    {d : Fin k → ℕ} {μ : Fin k → ℝ} {ψ : Fin k → L.Formula (Fin m)}
    (hw : IsNDimWitness L V N m φ k d μ ψ) (j : Fin k) :
    let B : ℝ := if d j = 0 then μ j else 2 * μ j
    0 ≤ B ∧ ∃ M₀ : ℕ, ∀ (d_top : ℕ), d j ≤ d_top → ∀ i : ℕ, M₀ ≤ Fintype.card (V i) →
      ∀ a : Fin m → V i, (ψ j).Realize a →
        (fiberCard (M := V i) φ a : ℝ) ≤
          B * (Fintype.card (V i) : ℝ) ^ ((d_top : ℝ) / (N : ℝ)) := by
  have hB : 0 ≤ if d j = 0 then μ j else 2 * μ j := by
    by_cases h0 : d j = 0
    · obtain ⟨c, hc⟩ := hw.2.1 j h0; simp [h0, hc]
    · simp only [h0, ↓reduceIte]; linarith [hw.2.2.1 j (Nat.pos_of_ne_zero h0)]
  obtain ⟨M₀, hM₀⟩ := hw.2.2.2 (if d j = 0 then 1 else μ j)
    (by by_cases h0 : d j = 0 <;> simp [h0, fun h ↦ hw.2.2.1 j (Nat.pos_of_ne_zero h)])
  refine ⟨hB, max M₀ 1, fun d_top hd_top i hi a ha ↦ ?_⟩
  have hi1 : (1 : ℝ) ≤ Fintype.card (V i) := by exact_mod_cast le_trans (le_max_right M₀ 1) hi
  have hval := (hM₀ i (le_trans (le_max_left M₀ 1) hi)).2 a j ha
  by_cases h0 : d j = 0
  · simp only [h0, ↓reduceIte] at hval hB ⊢; rw [hval]
    exact le_mul_of_one_le_right hB (Real.one_le_rpow hi1 (by positivity))
  · simp only [h0, ↓reduceIte] at hval hB ⊢
    exact le_trans (by linarith [(abs_lt.mp hval).2])
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hi1
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd_top) (Nat.cast_nonneg N))) hB)

private lemma realize_not_exists_of_fiberCard_zero {V : ℕ → Type*} [∀ k, Fintype (V k)]
    [∀ k, Nonempty (V k)] {L : Language.{0, 0}} [∀ k, L.Structure (V k)] {N m k : ℕ}
    {φ : L.Formula (Fin 1 ⊕ Fin m)} {d : Fin k → ℕ} {μ : Fin k → ℝ}
    {ψ : Fin k → L.Formula (Fin m)} (hw : IsNDimWitness L V N m φ k d μ ψ)
    (hcard : ∀ M₀ : ℕ, ∀ᶠ i in Filter.cofinite, M₀ ≤ Fintype.card (V i))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite) {j : Fin k}
    (hd0 : d j = 0) (hμ0 : μ j = 0) {b : Fin m → (U : Filter ℕ).Product V}
    (hψ : (ψ j).Realize b) :
    ∀ x : Fin 1 → (U : Filter ℕ).Product V, ¬ φ.Realize (Sum.elim x b) := by
  obtain ⟨M₀, hM₀⟩ := hw.2.2.2 1 zero_lt_one
  let σ_e : L.Sentence := Formula.iAlls (Fin m)
    (((ψ j).imp (Formula.iExs (Fin 1) (φ.relabel Sum.swap)).not).relabel Sum.inr)
  have hσM : (U : Filter ℕ).Product V ⊨ σ_e := (Ultraproduct.sentence_realize σ_e).mpr <|
    Filter.Eventually.mono (hU (hcard M₀)) fun i hi ↦ by
      simp only [σ_e, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
        Sum.elim_comp_inr, Formula.realize_imp, Formula.realize_not, Formula.realize_iExs]
      intro a ha ⟨x, hx⟩
      have hval := (hM₀ i hi).2 a j ha
      simp only [hd0, hμ0, ↓reduceIte, Nat.cast_eq_zero, fiberCard_def] at hval
      rw [show Sum.elim a x ∘ Sum.swap = Sum.elim x a by ext (_ | _) <;> rfl] at hx
      have hpos : 0 < Nat.card ↑{x | φ.Realize (Sum.elim x a)} :=
        Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, inferInstance⟩
      omega
  intro x hx
  have hma := (Formula.realize_iAlls.mp hσM) b
  simp only [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_imp, Formula.realize_not,
    Formula.realize_iExs] at hma
  exact hma hψ ⟨x, by rwa [show Sum.elim b x ∘ Sum.swap = Sum.elim x b by ext (_ | _) <;> rfl]⟩

private lemma fiberCard_sum_le_of_kInconsistent {L : Language.{0, 0}} {W : Type*} [Finite W]
    [L.Structure W] {m d_r T k_r : ℕ} (hk1 : 1 ≤ k_r)
    (φ : L.Formula (Fin 1 ⊕ Fin m)) (φ_r : L.Formula (Fin 1 ⊕ Fin d_r))
    (b_i : Fin m → W) (seq_i : Fin T → Fin d_r → W)
    (hinc : ∀ J : Finset (Fin T), J.card = k_r →
      ¬ ∃ x : Fin 1 → W, ∀ t ∈ J, φ_r.Realize (Sum.elim x (seq_i t))) :
    ∑ t : Fin T, fiberCard (M := W) (pairConjFormula φ φ_r)
        (Sum.elim b_i (seq_i t) ∘ finSumFinEquiv.symm) ≤
      (k_r - 1) * fiberCard (M := W) φ b_i := by
  classical
  let _ := Fintype.ofFinite W
  let Sφ : Finset (Fin 1 → W) := Finset.univ.filter fun x ↦ φ.Realize (Sum.elim x b_i)
  have hterm : ∀ t : Fin T,
      fiberCard (M := W) (pairConjFormula φ φ_r) (Sum.elim b_i (seq_i t) ∘ finSumFinEquiv.symm) =
        (Sφ.filter fun x ↦ φ_r.Realize (Sum.elim x (seq_i t))).card := fun t ↦ by
    rw [fiberCard_eq_finset_card]
    exact congrArg Finset.card (Finset.ext fun x ↦ by
      simp [Sφ, realize_pairConjFormula])
  simp_rw [hterm, fiberCard_eq_finset_card]
  have hswap : ∑ t : Fin T, (Sφ.filter fun x ↦ φ_r.Realize (Sum.elim x (seq_i t))).card =
      ∑ x ∈ Sφ, (Finset.univ.filter fun t : Fin T ↦ φ_r.Realize (Sum.elim x (seq_i t))).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ ↦ ?_; by_contra! hgt
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact hinc J (hJ_card.trans (by omega)) ⟨x, fun t ht ↦ (Finset.mem_filter.mp (hJ_sub ht)).2⟩

private lemma divides_contradict_ge {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)]
    {L : Language.{0, 0}} [∀ k, L.Structure (V k)] {N : ℕ}
    (hcard : ∀ M₀ : ℕ, ∀ᶠ k in Filter.cofinite, M₀ ≤ Fintype.card (V k))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {A : Set ((U : Filter ℕ).Product V)}
    {m d_r k_j : ℕ} {φ : L.Formula (Fin 1 ⊕ Fin m)} {c_b : Fin m → ↥A}
    {d₀ : Fin k_j → ℕ} {μ₀ : Fin k_j → ℝ} {ψ₀ : Fin k_j → L.Formula (Fin m)} {j₀ : Fin k_j}
    (hw₀ : IsNDimWitness L V N m φ k_j d₀ μ₀ ψ₀)
    (hψ₀ : (ψ₀ j₀).Realize (Subtype.val ∘ c_b))
    {φ_r : L.Formula (Fin 1 ⊕ Fin d_r)} {c_r : Fin d_r → (U : Filter ℕ).Product V}
    (hdiv : φ_r.DividesOver ((U : Filter ℕ).Product V) A c_r)
    {k' : ℕ} {d' : Fin k' → ℕ} {μ' : Fin k' → ℝ} {ψ' : Fin k' → L.Formula (Fin (m + d_r))}
    {j_r : Fin k'} (hw' : IsNDimWitness L V N (m + d_r) (pairConjFormula φ φ_r) k' d' μ' ψ')
    (hψ' : (ψ' j_r).Realize (Sum.elim (Subtype.val ∘ c_b) c_r ∘ finSumFinEquiv.symm))
    (hd_le : d₀ j₀ ≤ d' j_r) (hpos_r : 0 < μ' j_r) : False := by
  classical
  let M := (U : Filter ℕ).Product V; let b : Fin m → M := Subtype.val ∘ c_b
  obtain ⟨k_inc, hk2, seq, htp, hinc⟩ := Formula.dividesOver_iff.mp hdiv
  have hψ'_seq : ∀ n : ℕ, (ψ' j_r).Realize (Sum.elim b (seq n) ∘ finSumFinEquiv.symm) :=
    fun n ↦ by
      let θ' : L.Formula (Fin m ⊕ Fin d_r) := (ψ' j_r).relabel finSumFinEquiv.symm
      have h1 := sameTupleTypeOver_iff.mp (sameTupleTypeOver_sum_const_local c_b (htp n))
        ((L.lhomWithConstants ↥A).onFormula θ')
      rw [realize_lhomWithConstants_formula_local, realize_lhomWithConstants_formula_local] at h1
      simpa only [θ', Formula.realize_relabel] using h1.mpr (by simpa [θ'] using hψ')
  obtain ⟨_, M₀, hM₀⟩ := isNDimWitness_upper hw₀ j₀
  let B₀ : ℝ := if d₀ j₀ = 0 then μ₀ j₀ else 2 * μ₀ j₀
  obtain ⟨M₁, hM₁⟩ := hw'.2.2.2 (μ' j_r / 2) (by linarith)
  obtain ⟨T, hT⟩ := exists_nat_gt (((k_inc - 1 : ℕ) : ℝ) * B₀ / (μ' j_r / 2))
  let θ_inc : L.Formula (Fin m ⊕ (Fin T × Fin d_r)) :=
    (ψ₀ j₀).relabel Sum.inl ⊓
    (Formula.iInf fun t : Fin T ↦ (ψ' j_r).relabel
      (Sum.elim Sum.inl (fun c ↦ Sum.inr (t, c)) ∘ (finSumFinEquiv (m := m) (n := d_r)).symm)) ⊓
    (Formula.iInf fun J : {J : Finset (Fin T) // J.card = k_inc} ↦
      (Formula.iExs (Fin 1) (Formula.iInf fun t : J.1 ↦
        φ_r.relabel (Sum.elim Sum.inr fun s ↦ Sum.inl (Sum.inr (t.1, s))))).not)
  have hσM : M ⊨ Formula.iExs (Fin m ⊕ (Fin T × Fin d_r)) (θ_inc.relabel Sum.inr) := by
    refine Formula.realize_iExs.mpr ⟨Sum.elim b (fun p ↦ seq p.1 p.2), ?_⟩
    rw [Formula.realize_relabel, Sum.elim_comp_inr]
    simp only [θ_inc, Formula.realize_inf, Formula.realize_relabel, Formula.realize_iInf,
      Formula.realize_not, Formula.realize_iExs]
    refine ⟨⟨hψ₀, fun t ↦ ?_⟩, fun ⟨J, hJ⟩ ⟨x, hx⟩ ↦ ?_⟩
    · rw [show (Sum.elim b (fun p : Fin T × Fin d_r ↦ seq p.1 p.2)) ∘
          (Sum.elim Sum.inl (fun c ↦ Sum.inr (t, c)) ∘ finSumFinEquiv.symm) =
          Sum.elim b (seq t) ∘ finSumFinEquiv.symm by
        ext s; dsimp [Function.comp_apply]; cases finSumFinEquiv.symm s <;> rfl]
      exact hψ'_seq t
    · refine Formula.isKInconsistentIn_iff.mp hinc (J.image Fin.val)
        (by rw [Finset.card_image_of_injective J Fin.val_injective, hJ]) ⟨x, fun n hn ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn; have hxt := hx ⟨t, ht⟩
      rwa [show Sum.elim (Sum.elim b (fun p : Fin T × Fin d_r ↦ seq p.1 p.2)) x ∘
        Sum.elim Sum.inr (fun s ↦ Sum.inl (Sum.inr (t, s))) = Sum.elim x (seq t) by
        ext (_ | _) <;> rfl] at hxt
  rw [Ultraproduct.sentence_realize] at hσM
  obtain ⟨i, hi_σ, hi_card⟩ := (hσM.and (hU (hcard (max (max M₀ M₁) 1)))).exists
  have hi₀ : M₀ ≤ Fintype.card (V i) := by omega
  have hi₁ : M₁ ≤ Fintype.card (V i) := by omega
  have hi_pos : (1 : ℝ) ≤ Fintype.card (V i) := by
    exact_mod_cast (by omega : 1 ≤ Fintype.card (V i))
  obtain ⟨uv, huv⟩ := Formula.realize_iExs.mp hi_σ
  rw [Formula.realize_relabel, Sum.elim_comp_inr] at huv
  simp only [θ_inc, Formula.realize_inf, Formula.realize_relabel, Formula.realize_iInf,
    Formula.realize_not, Formula.realize_iExs] at huv
  let b_i : Fin m → V i := fun s ↦ uv (.inl s)
  let seq_i : Fin T → Fin d_r → V i := fun t s ↦ uv (.inr (t, s))
  have hdc_real : ∑ t : Fin T, (fiberCard (M := V i) (pairConjFormula φ φ_r)
      (Sum.elim b_i (seq_i t) ∘ finSumFinEquiv.symm) : ℝ) ≤
      ((k_inc - 1 : ℕ) : ℝ) * (fiberCard (M := V i) φ b_i : ℝ) := by
    exact_mod_cast fiberCard_sum_le_of_kInconsistent (W := V i) (by omega : 1 ≤ k_inc) φ φ_r b_i
      seq_i fun J hJ ⟨x, hx⟩ ↦ huv.2 ⟨J, hJ⟩ ⟨x, fun ⟨t, ht⟩ ↦ by
        have hxt := hx t ht
        rwa [show Sum.elim uv x ∘ Sum.elim Sum.inr (fun s ↦ Sum.inl (Sum.inr (t, s))) =
          Sum.elim x (seq_i t) by ext (_ | _) <;> rfl]⟩
  have hlb : ∀ t : Fin T, (μ' j_r / 2) * (Fintype.card (V i) : ℝ) ^ ((d' j_r : ℝ) / (N : ℝ)) ≤
      (fiberCard (M := V i) (pairConjFormula φ φ_r)
        (Sum.elim b_i (seq_i t) ∘ finSumFinEquiv.symm) : ℝ) := fun t ↦ by
    have hrel : uv ∘ (Sum.elim Sum.inl (fun c ↦ Sum.inr (t, c)) ∘ finSumFinEquiv.symm) =
        Sum.elim b_i (seq_i t) ∘ finSumFinEquiv.symm := by
      ext s; dsimp [Function.comp_apply]; cases finSumFinEquiv.symm s <;> rfl
    have hval := (hM₁ i hi₁).2 _ j_r (hrel ▸ huv.1.2 t)
    by_cases hdr0 : d' j_r = 0
    · simp only [hdr0, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, ↓reduceIte] at hval ⊢
      linarith
    · simp only [hdr0, ↓reduceIte] at hval; linarith [(abs_lt.mp hval).1]
  have hpow_pos : (0 : ℝ) < (Fintype.card (V i) : ℝ) ^ ((d' j_r : ℝ) / (N : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hchain : (T : ℝ) * (μ' j_r / 2) * (Fintype.card (V i) : ℝ) ^ ((d' j_r : ℝ) / (N : ℝ)) ≤
      ((k_inc - 1 : ℕ) : ℝ) * B₀ * (Fintype.card (V i) : ℝ) ^ ((d' j_r : ℝ) / (N : ℝ)) := by
    calc (T : ℝ) * (μ' j_r / 2) * _
        = ∑ _t : Fin T, (μ' j_r / 2) * _ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ t : Fin T, _ := Finset.sum_le_sum fun t _ ↦ hlb t
      _ ≤ ((k_inc - 1 : ℕ) : ℝ) * (fiberCard (M := V i) φ b_i : ℝ) := hdc_real
      _ ≤ ((k_inc - 1 : ℕ) : ℝ) * (B₀ * _) :=
          mul_le_mul_of_nonneg_left (hM₀ (d' j_r) hd_le i hi₀ b_i huv.1.1) (Nat.cast_nonneg _)
      _ = _ := by ring
  linarith [(div_lt_iff₀ (by linarith)).mp hT, le_of_mul_le_mul_right hchain hpow_pos]

private lemma succ_cov_contradict {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)]
    {L : Language.{0, 0}} [∀ k, L.Structure (V k)] {N : ℕ} (hN : IsNDimAsymptoticClass L V N)
    (hcard : ∀ M₀ : ℕ, ∀ᶠ k in Filter.cofinite, M₀ ≤ Fintype.card (V k))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {A : Set ((U : Filter ℕ).Product V)}
    {m : ℕ} {φ : L.Formula (Fin 1 ⊕ Fin m)} {c_b : Fin m → ↥A}
    {k₀ : ℕ} {d₀ : Fin k₀ → ℕ} {μ₀ : Fin k₀ → ℝ} {ψ₀ : Fin k₀ → L.Formula (Fin m)} {j₀ : Fin k₀}
    (hw₀ : IsNDimWitness L V N m φ k₀ d₀ μ₀ ψ₀) (hψ₀ : (ψ₀ j₀).Realize (Subtype.val ∘ c_b))
    {D : List ((d : ℕ) × L.Formula (Fin 1 ⊕ Fin d) × (Fin d → (U : Filter ℕ).Product V))}
    (hD : ∀ item ∈ D, item.2.1.DividesOver ((U : Filter ℕ).Product V) A item.2.2)
    {m' : ℕ} {φ_q : L.Formula (Fin 1 ⊕ Fin m')} (c_B : Fin m' → (U : Filter ℕ).Product V)
    (hcov : ∀ x : Fin 1 → (U : Filter ℕ).Product V, φ_q.Realize (Sum.elim x c_B) →
      φ.Realize (Sum.elim x (Subtype.val ∘ c_b)) ∧
        ∃ item ∈ D, item.2.1.Realize (Sum.elim x item.2.2))
    {k_q : ℕ} {d_q : Fin k_q → ℕ} {μ_q : Fin k_q → ℝ} {ψ_q : Fin k_q → L.Formula (Fin m')}
    {j_q : Fin k_q} (hw_q : IsNDimWitness L V N m' φ_q k_q d_q μ_q ψ_q)
    (hj_q : (ψ_q j_q).Realize c_B) {d' : ℕ} (hd₀_le : d₀ j₀ ≤ d' + 1)
    (hgt_q : d' < d_q j_q) : False := by
  classical
  have hd_q_pos : 0 < d_q j_q := by omega
  have hμ_q_pos : 0 < μ_q j_q := hw_q.2.2.1 j_q hd_q_pos
  have hitem_bound : ∀ idx : Fin D.length,
      ∃ (k_i : ℕ) (d_i : Fin k_i → ℕ) (μ_i : Fin k_i → ℝ)
        (ψ_i : Fin k_i → L.Formula (Fin (m + (D[idx]).1))) (j_r : Fin k_i),
        IsNDimWitness L V N (m + (D[idx]).1) (pairConjFormula φ (D[idx]).2.1) k_i d_i μ_i ψ_i ∧
        (ψ_i j_r).Realize (Sum.elim (Subtype.val ∘ c_b) (D[idx]).2.2 ∘ finSumFinEquiv.symm) ∧
        d_i j_r ≤ d' := fun idx ↦ by
    obtain ⟨k_i, d_i, μ_i, ψ_i, hd_i, hμ0_i, hμpos_i, hlim_i⟩ :=
      hN.2 _ (pairConjFormula φ (D[idx]).2.1)
    let hw_i : IsNDimWitness L V N _ (pairConjFormula φ (D[idx]).2.1) k_i d_i μ_i ψ_i :=
      ⟨hd_i, hμ0_i, hμpos_i, hlim_i⟩
    obtain ⟨j_r, hj_r⟩ := isNDimWitness_pick hw_i hcard hU
      (Sum.elim (Subtype.val ∘ c_b) (D[idx]).2.2 ∘ finSumFinEquiv.symm)
    refine ⟨k_i, d_i, μ_i, ψ_i, j_r, hw_i, hj_r, ?_⟩
    by_contra! hgt_r
    exact divides_contradict_ge hcard U hU hw₀ hψ₀ (hD _ (List.getElem_mem idx.2))
      hw_i hj_r (hd₀_le.trans (by omega)) (hμpos_i j_r (by omega))
  choose k_idx d_idx μ_idx ψ_idx j_idx hw_idx hj_idx hd_idx using hitem_bound
  let B_idx : Fin D.length → ℝ := fun idx ↦
    if d_idx idx (j_idx idx) = 0 then μ_idx idx (j_idx idx) else 2 * μ_idx idx (j_idx idx)
  have hM_idx_all : ∀ idx : Fin D.length, ∃ M_i : ℕ, ∀ i : ℕ, M_i ≤ Fintype.card (V i) →
      ∀ a, (ψ_idx idx (j_idx idx)).Realize a →
        (fiberCard (M := V i) (pairConjFormula φ (D[idx]).2.1) a : ℝ) ≤
          B_idx idx * (Fintype.card (V i) : ℝ) ^ ((d' : ℝ) / (N : ℝ)) := fun idx ↦
    (isNDimWitness_upper (hw_idx idx) (j_idx idx)).2.imp fun _ hM_i ↦ hM_i d' (hd_idx idx)
  choose M_idx hM_idx using hM_idx_all
  let B_D : ℝ := ∑ idx : Fin D.length, B_idx idx
  have hBD_nonneg : 0 ≤ B_D :=
    Finset.sum_nonneg fun idx _ ↦ (isNDimWitness_upper (hw_idx idx) (j_idx idx)).1
  obtain ⟨M_q, hM_q⟩ := hw_q.2.2.2 (μ_q j_q / 2) (by linarith)
  let Z : ℝ := 2 * B_D / μ_q j_q + 1
  let M_all := max (max M_q (max (Nat.ceil (Z ^ N)) 1)) (Finset.univ.sup M_idx)
  let P_D := Σ idx : Fin D.length, Fin (D[idx]).1
  let covSubst (idx : Fin D.length) : Fin (m + (D[idx]).1) → Fin m' ⊕ (Fin m ⊕ P_D) :=
    Sum.elim (fun a ↦ .inr (.inl a)) (fun t ↦ .inr (.inr ⟨idx, t⟩)) ∘
      (finSumFinEquiv (m := m) (n := (D[idx]).1)).symm
  let θ_cov : L.Formula (Fin m' ⊕ (Fin m ⊕ P_D)) :=
    (ψ_q j_q).relabel Sum.inl ⊓
    (Formula.iInf fun idx : Fin D.length ↦ (ψ_idx idx (j_idx idx)).relabel (covSubst idx)) ⊓
    Formula.iAlls (Fin 1)
      ((φ_q.relabel (Sum.elim Sum.inr fun t ↦ Sum.inl (.inl t))).imp
        (Formula.iSup fun idx : Fin D.length ↦
          (pairConjFormula φ (D[idx]).2.1).relabel
            (Sum.elim Sum.inr fun s ↦ Sum.inl (covSubst idx s))))
  have hσ_cov_M : (U : Filter ℕ).Product V ⊨
      Formula.iExs (Fin m' ⊕ (Fin m ⊕ P_D)) (θ_cov.relabel Sum.inr) := by
    refine Formula.realize_iExs.mpr
      ⟨Sum.elim c_B (Sum.elim (Subtype.val ∘ c_b) (fun p : P_D ↦ (D[p.1]).2.2 p.2)), ?_⟩
    rw [Formula.realize_relabel, Sum.elim_comp_inr]
    simp only [θ_cov, Formula.realize_inf, Formula.realize_relabel, Formula.realize_iInf,
      Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iSup]
    refine ⟨⟨hj_q, fun idx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [show Sum.elim c_B (Sum.elim (Subtype.val ∘ c_b) fun p : P_D ↦ (D[p.1]).2.2 p.2) ∘
          covSubst idx = Sum.elim (Subtype.val ∘ c_b) (D[idx]).2.2 ∘ finSumFinEquiv.symm by
        ext s; dsimp [Function.comp_apply, covSubst]; cases finSumFinEquiv.symm s <;> rfl]
      exact hj_idx idx
    · rw [show Sum.elim (Sum.elim c_B _) x ∘ Sum.elim Sum.inr (fun t ↦ Sum.inl (.inl t)) =
        Sum.elim x c_B by ext (_ | _) <;> rfl] at hx
      obtain ⟨hφ_x, item, hmem, hreal⟩ := hcov x hx
      obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hmem
      let j : Fin D.length := ⟨idx, hidx_lt⟩
      refine ⟨j, ?_⟩
      rw [show Sum.elim (Sum.elim c_B
          (Sum.elim (Subtype.val ∘ c_b) fun p : P_D ↦ (D[p.1]).2.2 p.2)) x ∘
          Sum.elim Sum.inr (fun s ↦ Sum.inl (covSubst j s)) =
          Sum.elim x (Sum.elim (Subtype.val ∘ c_b) (D[j]).2.2 ∘ finSumFinEquiv.symm) by
        ext (a | b); · rfl
        · dsimp [Function.comp_apply, Sum.elim_inr, covSubst]
          cases finSumFinEquiv.symm b <;> rfl]
      exact (realize_pairConjFormula φ (D[j]).2.1 x _ _).mpr ⟨hφ_x, hreal⟩
  rw [Ultraproduct.sentence_realize] at hσ_cov_M
  obtain ⟨i, hi_cov, hi_card⟩ := (hσ_cov_M.and (hU (hcard M_all))).exists
  have hi_q : M_q ≤ Fintype.card (V i) := by omega
  have hi_Z : Nat.ceil (Z ^ N) ≤ Fintype.card (V i) := by omega
  have hi_1 : (1 : ℝ) ≤ Fintype.card (V i) := by exact_mod_cast (by omega : 1 ≤ Fintype.card (V i))
  have hi_idx : ∀ idx : Fin D.length, M_idx idx ≤ Fintype.card (V i) := fun idx ↦
    le_trans (Finset.le_sup (f := M_idx) (Finset.mem_univ idx)) (by omega)
  obtain ⟨uv, huv⟩ := Formula.realize_iExs.mp hi_cov
  rw [Formula.realize_relabel, Sum.elim_comp_inr] at huv
  simp only [θ_cov, Formula.realize_inf, Formula.realize_relabel, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iSup] at huv
  let b'_i : Fin m' → V i := fun s ↦ uv (.inl s)
  let b_i : Fin m → V i := fun s ↦ uv (.inr (.inl s))
  let c_i (idx : Fin D.length) : Fin (D[idx]).1 → V i := fun t ↦ uv (.inr (.inr ⟨idx, t⟩))
  have hval_q := (hM_q i hi_q).2 b'_i j_q huv.1.1
  simp only [hd_q_pos.ne', ↓reduceIte] at hval_q
  have hlb_q : (μ_q j_q / 2) * (Fintype.card (V i) : ℝ) ^ ((d_q j_q : ℝ) / (N : ℝ)) <
      (fiberCard (M := V i) φ_q b'_i : ℝ) := by linarith [(abs_lt.mp hval_q).1]
  have hsub_fib : fiberCard (M := V i) φ_q b'_i ≤ ∑ idx : Fin D.length,
      fiberCard (M := V i) (pairConjFormula φ (D[idx]).2.1)
        (Sum.elim b_i (c_i idx) ∘ finSumFinEquiv.symm) := by
    simp_rw [fiberCard_eq_finset_card]
    refine (Finset.card_le_card fun x hx ↦ ?_).trans Finset.card_biUnion_le
    have hx_q : φ_q.Realize (Sum.elim uv x ∘ Sum.elim Sum.inr fun t ↦ Sum.inl (.inl t)) := by
      rw [show Sum.elim uv x ∘ Sum.elim Sum.inr (fun t ↦ Sum.inl (.inl t)) = Sum.elim x b'_i by
        ext (_ | _) <;> rfl]
      exact (Finset.mem_filter.mp hx).2
    obtain ⟨idx, hidx⟩ := huv.2 x hx_q
    refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, ?_⟩⟩
    rwa [show Sum.elim uv x ∘ Sum.elim Sum.inr (fun s ↦ Sum.inl (covSubst idx s)) =
        Sum.elim x (Sum.elim b_i (c_i idx) ∘ finSumFinEquiv.symm) by
      ext (a | b); · rfl
      · dsimp [Function.comp_apply, Sum.elim_inr, covSubst]
        cases finSumFinEquiv.symm b <;> rfl] at hidx
  have hub_fib : (fiberCard (M := V i) φ_q b'_i : ℝ) ≤
      B_D * (Fintype.card (V i) : ℝ) ^ ((d' : ℝ) / (N : ℝ)) := by
    refine le_trans (by exact_mod_cast hsub_fib) (le_trans (Finset.sum_le_sum fun idx _ ↦
      hM_idx idx i (hi_idx idx) _ ?_) (by rw [← Finset.sum_mul]))
    rw [show Sum.elim b_i (c_i idx) ∘ finSumFinEquiv.symm = uv ∘ covSubst idx by
      ext s; dsimp [Function.comp_apply, covSubst]; cases finSumFinEquiv.symm s <;> rfl]
    exact huv.1.2 idx
  have hZ_nonneg : 0 ≤ Z := by dsimp [Z]; positivity
  have hZ_le : Z ≤ (Fintype.card (V i) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
    have hpow := Real.rpow_le_rpow (pow_nonneg hZ_nonneg N) (Nat.ceil_le.mp hi_Z)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ))
    rwa [← Real.rpow_natCast Z N, ← Real.rpow_mul hZ_nonneg,
      mul_one_div_cancel (by exact_mod_cast (by have := hw_q.1 j_q; omega : N ≠ 0)),
      Real.rpow_one] at hpow
  have hBD_lt : B_D < (μ_q j_q / 2) * (Fintype.card (V i) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
    have hZ_gt : 2 * B_D / μ_q j_q < (Fintype.card (V i) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
      dsimp [Z] at hZ_le; linarith
    linarith [(div_lt_iff₀ hμ_q_pos).mp hZ_gt]
  have hlt_bd := calc
    B_D * (Fintype.card (V i) : ℝ) ^ ((d' : ℝ) / (N : ℝ))
      < ((μ_q j_q / 2) * (Fintype.card (V i) : ℝ) ^ ((1 : ℝ) / (N : ℝ))) *
          (Fintype.card (V i) : ℝ) ^ ((d' : ℝ) / (N : ℝ)) :=
        mul_lt_mul_of_pos_right hBD_lt (Real.rpow_pos_of_pos (by linarith) _)
    _ = (μ_q j_q / 2) * (Fintype.card (V i) : ℝ) ^ ((d' + 1 : ℕ) / (N : ℝ)) := by
        rw [Nat.cast_add_one, add_div, Real.rpow_add (by linarith), mul_comm ( _ ^ ((d' : ℝ) / _)),
          ← mul_assoc]
    _ ≤ (μ_q j_q / 2) * (Fintype.card (V i) : ℝ) ^ ((d_q j_q : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hi_1
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : d' + 1 ≤ d_q j_q))
            (Nat.cast_nonneg N))) (by linarith)
  linarith

/-- **Elwes (Corollary 2.8)**: in any non-principal ultraproduct of an $N$-dimensional
asymptotic class with `|V k| → ∞`, every complete `1`-type over any parameter set `A` has
`SU`-rank at most `N` (i.e., `¬ SURankGe M (N + 1) p`). -/
theorem not_suRankGe_succ_of_isNDimAsymptoticClass {V : ℕ → Type*} [∀ k, Fintype (V k)]
    [∀ k, Nonempty (V k)] {L : Language.{0, 0}} [∀ k, L.Structure (V k)] {N : ℕ}
    (hN : IsNDimAsymptoticClass L V N)
    (hcard : ∀ M₀ : ℕ, ∀ᶠ k in Filter.cofinite, M₀ ≤ Fintype.card (V k))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (A : Set ((U : Filter ℕ).Product V))
    (p : (L[[A]].completeTheory ((U : Filter ℕ).Product V)).CompleteType (Fin 1)) :
    ¬ SURankGe ((U : Filter ℕ).Product V) ((N + 1 : ℕ) : Ordinal.{0}) p := by
  classical
  let M := (U : Filter ℕ).Product V
  have hind : ∀ (d_max : ℕ) (A : Set M) (p : (L[[A]].completeTheory M).CompleteType (Fin 1)),
      DimBound V N U A p d_max → ¬ SURankGe M ((d_max + 1 : ℕ) : Ordinal.{0}) p := by
    intro d_max
    induction d_max with
    | zero =>
      intro A p ⟨m, φ, c_b, k₀, d₀, μ₀, ψ₀, j₀, hw₀, hψ₀, _, θ, hθ_mem, hθ_eq⟩ hsu
      obtain ⟨B, hAB, q, hfork, -⟩ := suRankGe_iff.mp hsu 0 (by simp)
      obtain ⟨hext, χ, hχ_mem, hχ_fork⟩ := isForkingTypeExtension_iff.mp hfork
      obtain ⟨D, hD, hcov⟩ := Formula.forksOver_iff.mp hχ_fork
      let θB : L[[B]].Formula (Fin 1) := (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula θ
      obtain ⟨x₀, hx₀⟩ := completeType_exists_realize_of_mem_local q
        (completeType_inf_mem_local q (hext θ hθ_mem) hχ_mem)
      rw [Formula.realize_inf] at hx₀
      have hθ_x₀ : φ.Realize (Sum.elim x₀ (Subtype.val ∘ c_b)) := by
        rw [← hθ_eq x₀, ← Formula.realize_toAmbient, ← Formula.toAmbient_onFormula_inclusion hAB θ]
        exact (Formula.realize_toAmbient θB).mpr hx₀.1
      obtain ⟨⟨d_r, φ_r, c_r⟩, hitem, hitem_real⟩ :=
        hcov x₀ ((Formula.realize_toAmbient χ).mpr hx₀.2)
      obtain ⟨k', d', μ', ψ', hd', hμ'0, hμ'pos, hlim'⟩ := hN.2 (m + d_r) (pairConjFormula φ φ_r)
      let hw' : IsNDimWitness L V N (m + d_r) (pairConjFormula φ φ_r) k' d' μ' ψ' :=
        ⟨hd', hμ'0, hμ'pos, hlim'⟩
      obtain ⟨j_r, hj_r⟩ :=
        isNDimWitness_pick hw' hcard hU (Sum.elim (Subtype.val ∘ c_b) c_r ∘ finSumFinEquiv.symm)
      by_cases hdr0 : d' j_r = 0
      · obtain ⟨c', hc'⟩ := hμ'0 j_r hdr0
        by_cases hc'0 : c' = 0
        · exact realize_not_exists_of_fiberCard_zero hw' hcard hU hdr0
            (hc'.trans (by simp [hc'0])) hj_r x₀
            ((realize_pairConjFormula φ φ_r x₀ _ c_r).mpr ⟨hθ_x₀, hitem_real⟩)
        · exact divides_contradict_ge hcard U hU hw₀ hψ₀ (hD _ hitem) hw' hj_r
            (by omega) (hc'.symm ▸ by exact_mod_cast Nat.pos_of_ne_zero hc'0)
      · exact divides_contradict_ge hcard U hU hw₀ hψ₀ (hD _ hitem) hw' hj_r
          (by omega) (hμ'pos j_r (Nat.pos_of_ne_zero hdr0))
    | succ d' ih =>
      intro A p ⟨m, φ, c_b, k₀, d₀, μ₀, ψ₀, j₀, hw₀, hψ₀, hd₀_le, θ, hθ_mem, hθ_eq⟩ hsu
      obtain ⟨B, hAB, q, hfork, hsu_q⟩ := suRankGe_iff.mp hsu ((d' + 1 : ℕ) : Ordinal.{0})
        (by exact_mod_cast Nat.lt_succ_self (d' + 1))
      obtain ⟨hext, χ, hχ_mem, hχ_fork⟩ := isForkingTypeExtension_iff.mp hfork
      obtain ⟨D, hD, hcov⟩ := Formula.forksOver_iff.mp hχ_fork
      let θB : L[[B]].Formula (Fin 1) := (L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula θ
      have hθχ_mem : Formula.equivSentence (θB ⊓ χ) ∈ q :=
        completeType_inf_mem_local q (hext θ hθ_mem) hχ_mem
      obtain ⟨m', φ_q, c_B, hφ_q_eq⟩ := exists_formula_param_of_withConstants (θB ⊓ χ)
      obtain ⟨k_q, d_q, μ_q, ψ_q, hd_q, hμ_q0, hμ_qpos, hlim_q⟩ := hN.2 m' φ_q
      let hw_q : IsNDimWitness L V N m' φ_q k_q d_q μ_q ψ_q := ⟨hd_q, hμ_q0, hμ_qpos, hlim_q⟩
      obtain ⟨j_q, hj_q⟩ := isNDimWitness_pick hw_q hcard hU (Subtype.val ∘ c_B)
      have hq_le : d_q j_q ≤ d' := by
        by_contra! hgt_q
        refine succ_cov_contradict hN hcard U hU hw₀ hψ₀ hD (Subtype.val ∘ c_B) ?_ hw_q hj_q
          hd₀_le hgt_q
        intro x hx; have hθχ_x := (hφ_q_eq x).mpr hx; rw [Formula.realize_inf] at hθχ_x
        have hφ_x : φ.Realize (Sum.elim x (Subtype.val ∘ c_b)) := by
          rw [← hθ_eq x, ← Formula.realize_toAmbient,
            ← Formula.toAmbient_onFormula_inclusion hAB θ]
          exact (Formula.realize_toAmbient θB).mpr hθχ_x.1
        exact ⟨hφ_x, hcov x ((Formula.realize_toAmbient χ).mpr hθχ_x.2)⟩
      exact ih B q ⟨m', φ_q, c_B, k_q, d_q, μ_q, ψ_q, j_q, hw_q, hj_q, hq_le,
        θB ⊓ χ, hθχ_mem, hφ_q_eq⟩ hsu_q
  obtain ⟨k₀, d₀, μ₀, ψ₀, hd₀, hμ₀0, hμ₀pos, hlim₀⟩ := hN.2 0 (⊤ : L.Formula (Fin 1 ⊕ Fin 0))
  let hw₀ : IsNDimWitness L V N 0 (⊤ : L.Formula (Fin 1 ⊕ Fin 0)) k₀ d₀ μ₀ ψ₀ :=
    ⟨hd₀, hμ₀0, hμ₀pos, hlim₀⟩
  obtain ⟨j₀, hj₀⟩ := isNDimWitness_pick hw₀ hcard hU (Subtype.val ∘ (Fin.elim0 : Fin 0 → ↥A))
  have htop_mem : Formula.equivSentence (⊤ : L[[A]].Formula (Fin 1)) ∈ p := by
    obtain ⟨N', aN', haN'⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
    rw [← haN', Theory.CompleteType.formula_mem_typeOf]; simp
  exact hind N A p ⟨0, ⊤, Fin.elim0, k₀, d₀, μ₀, ψ₀, j₀, hw₀, hj₀, hd₀ j₀, ⊤, htop_mem,
    fun x ↦ by simp⟩

private lemma pathSet_adj_inter_eq_singleton {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : Set V} {c w : V} (hc : c ∈ C) (hadj : G.Adj c w) (hw : w ∉ C) :
    pathSet G w c ∩ C = {c} := by
  ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv_p, hv_C⟩ ↦ ?_, fun hvc ↦ by
    subst hvc
    exact ⟨right_mem_pathSet_of_edist_lt_top
      ((edist_eq_one_iff_adj.mpr hadj.symm).trans_lt ENat.one_lt_top), hc⟩⟩
  have hsp := (pathSet_split_of_mem hG hv_p).1
  rw [edist_eq_one_iff_adj.mpr hadj.symm] at hsp
  rcases eq_or_ne (G.edist w v) 0 with h0 | hne0
  · exact absurd (edist_eq_zero_iff.mp h0 ▸ hv_C) hw
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
      (lt_of_le_of_lt le_add_self (hsp.symm ▸ ENat.one_lt_top)).ne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (lt_of_le_of_lt le_self_add (hsp.symm ▸ ENat.one_lt_top)).ne
    rw [← hm, ← hn, ← Nat.cast_add] at hsp
    have hsum : m + n = 1 := Nat.cast_injective hsp
    have hm_ne : m ≠ 0 := fun hm0 ↦ hne0 (hm.symm.trans (by simp [hm0]))
    exact edist_eq_zero_iff.mp (hn.symm.trans (by rw [(by omega : n = 0)]; rfl))

/-- **Linear lower bound on `SU`-rank in $\mathcal{T}_\infty$**: in any model `V ⊨ T_infty`, for
every `ℓ : ℕ`, finite convex `C`, `c ∈ C`, and `b ∈ G.avoidBranchSphere c ℓ C`, the complete type
of `b` over `C` has `SURankGe V (ℓ : Ordinal.{0})`. -/
theorem suRankGe_avoidBranchSphere_T_infty {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) :
    ∀ (ℓ : ℕ) (C : Set V) (_hC : C.Finite) (_hconv : convClosure G C = C)
      (c : V) (_hc : c ∈ C) (b : V) (_hb : b ∈ G.avoidBranchSphere c ℓ C),
      @SURankGe Language.graph V Sg (Fin 1) (ℓ : Ordinal.{0}) C
        ((Language.graph[[C]].completeTheory V).typeOf ![b]) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hM
  intro ℓ
  induction ℓ with
  | zero => intro _ _ _ _ _ _ _; exact suRankGe_zero _
  | succ ℓ ih =>
    intro C hC hconv c hc b hb
    rw [suRankGe_iff]; intro β hβ
    have hβ_le : β ≤ (ℓ : Ordinal.{0}) :=
      Order.lt_add_one_iff.mp (by rwa [Nat.cast_add_one] at hβ)
    obtain ⟨p_cb, hp_cb, hlen_cb, hp_avoid⟩ := (mem_avoidBranchSphere_iff_of_isAcyclic hG).mp hb
    have hnot_nil : ¬ p_cb.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    cases p_cb with
    | nil => exact False.elim (hnot_nil Walk.Nil.nil)
    | @cons _ w₀ _ hadj p_tail =>
      have hp_tail : p_tail.IsPath := hp_cb.of_cons
      have hlen_tail : p_tail.length = ℓ := by rw [Walk.length_cons] at hlen_cb; omega
      have hw₀_not : w₀ ∉ C := fun hw₀C ↦ hadj.ne (hp_avoid w₀ (by simp) hw₀C).symm
      let C' : Set V := insert w₀ C; have hCC' : C ⊆ C' := Set.subset_insert w₀ C
      have hconv' : convClosure G C' = C' := convClosure_insert_neighbor hG hconv hc hadj hw₀_not
      have hb' : b ∈ G.avoidBranchSphere w₀ ℓ C' := by
        rw [mem_avoidBranchSphere_iff_of_isAcyclic hG]
        refine ⟨p_tail, hp_tail, hlen_tail, fun v hv hvC' ↦ ?_⟩
        rcases hvC' with rfl | hvC; · rfl
        · obtain rfl : v = c := hp_avoid v (by simp [hv]) hvC
          have hnd := hp_cb.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
          exact False.elim (hnd.1 hv)
      refine ⟨C', hCC', (Language.graph[[C']].completeTheory V).typeOf ![b],
        isForkingTypeExtension_iff.mpr ⟨fun ψ hψ ↦ ?_, ?_⟩,
        (ih C' (hC.insert w₀) hconv' w₀ (Set.mem_insert w₀ C) b hb').anti_left hβ_le⟩
      · rw [Theory.CompleteType.formula_mem_typeOf] at hψ ⊢
        let _ : (constantsOn ↥C).Structure V := constantsOn.structure Subtype.val
        let _ : (constantsOn ↥C').Structure V := constantsOn.structure Subtype.val
        let _ : (LHom.constantsOnMap (Set.inclusion hCC')).IsExpansionOn V :=
          constantsOnMap_isExpansionOn rfl
        let _ : (Language.graph.lhomWithConstantsMap (Set.inclusion hCC')).IsExpansionOn V :=
          LHom.sumMap_isExpansionOn _ _ V
        rwa [LHom.realize_onFormula]
      · let χ : Language.graph[[C']].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm
          (graphDistFormula (ℓ + 1) (.inl ⟨c, hCC' hc⟩) (.inr 0) ⊓
            graphDistFormula ℓ (.inl ⟨w₀, Set.mem_insert w₀ C⟩) (.inr 0))
        have hχ_real : ∀ x : V, χ.Realize ![x] ↔
            G.edist c x = (ℓ + 1 : ℕ) ∧ G.edist w₀ x = ℓ := fun x ↦ by
          rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
          dsimp [χ]; rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_inf,
            realize_graphDistFormula_iff_edist_eq, realize_graphDistFormula_iff_edist_eq]; rfl
        let φ_div : Language.graph.Formula (Fin 1 ⊕ Fin 2) :=
          graphDistFormula (ℓ + 1) (.inr 1) (.inl 0) ⊓
            graphDistFormula ℓ (.inr 0) (.inl 0) ⊓ graphDistFormula 1 (.inr 1) (.inr 0)
        have hφ_real : ∀ (x y z : V), φ_div.Realize (Sum.elim ![x] ![y, z]) ↔
            G.edist z x = (ℓ + 1 : ℕ) ∧ G.edist y x = ℓ ∧ G.edist z y = 1 := fun x y z ↦ by
          simp [φ_div, realize_graphDistFormula_iff_edist_eq, and_assoc]
        have hdiv : φ_div.DividesOver V C ![w₀, c] := by
          let emb := ((hinf c).sdiff (hC.insert w₀)).natEmbedding
          let w_seq : ℕ → V := fun n ↦ match n with | 0 => w₀ | k + 1 => (emb k).1
          have hw_adj : ∀ n, G.Adj c (w_seq n) := fun n ↦ match n with
            | 0 => hadj | k + 1 => (emb k).2.1
          have hw_not : ∀ n, w_seq n ∉ C := fun n ↦ match n with
            | 0 => hw₀_not | k + 1 => fun hm ↦ (emb k).2.2 (Set.mem_insert_of_mem w₀ hm)
          have hw_inj : Function.Injective w_seq := fun n₁ n₂ heq ↦ by
            rcases n₁ with _ | k₁ <;> rcases n₂ with _ | k₂
            · rfl
            · exact False.elim ((emb k₂).2.2 (by
                have h' : w₀ = (emb k₂).1 := heq; rw [← h']; exact Set.mem_insert w₀ C))
            · exact False.elim ((emb k₁).2.2 (by
                have h' : (emb k₁).1 = w₀ := heq; rw [h']; exact Set.mem_insert w₀ C))
            · exact congrArg Nat.succ (emb.injective (Subtype.ext heq))
          refine Formula.dividesOver_iff.mpr ⟨2, le_rfl, fun n ↦ ![w_seq n, c], fun n ↦ ?_, ?_⟩
          · refine sameTupleTypeOver_of_edist_eq G rfl hM C (fun i j ↦ ?_) (fun i u hu ↦ ?_)
            · fin_cases i <;> fin_cases j <;>
                simp [edist_eq_one_iff_adj.mpr (hw_adj n), edist_eq_one_iff_adj.mpr hadj,
                  edist_eq_one_iff_adj.mpr (hw_adj n).symm, edist_eq_one_iff_adj.mpr hadj.symm]
            · fin_cases i
              · change G.edist (w_seq n) u = G.edist w₀ u
                rw [edist_eq_add_of_pathSet_inter_eq_singleton hG hconv hc
                  ((edist_eq_one_iff_adj.mpr (hw_adj n).symm).trans_lt ENat.one_lt_top)
                  (pathSet_adj_inter_eq_singleton hG hc (hw_adj n) (hw_not n)) u hu,
                  edist_eq_add_of_pathSet_inter_eq_singleton hG hconv hc
                  ((edist_eq_one_iff_adj.mpr hadj.symm).trans_lt ENat.one_lt_top)
                  (pathSet_adj_inter_eq_singleton hG hc hadj hw₀_not) u hu,
                  edist_eq_one_iff_adj.mpr (hw_adj n).symm, edist_eq_one_iff_adj.mpr hadj.symm]
              · rfl
          · rw [Formula.isKInconsistentIn_iff]; rintro J hJ ⟨x, hx⟩
            obtain ⟨n₁, n₂, hne, rfl⟩ := Finset.card_eq_two.mp hJ
            have heq_x : ![x 0] = x := funext fun i ↦ by fin_cases i; rfl
            have h1 := (hφ_real (x 0) (w_seq n₁) c).mp (heq_x ▸ hx n₁ (by simp))
            have h2 := (hφ_real (x 0) (w_seq n₂) c).mp (heq_x ▸ hx n₂ (by simp))
            have hcx_lt : G.edist c (x 0) < ⊤ := h1.1 ▸ ENat.natCast_lt_top (ℓ + 1)
            have hw₁_p : w_seq n₁ ∈ pathSet G c (x 0) :=
              (mem_pathSet_iff_edist_add_eq hG hcx_lt).mpr
                (by rw [edist_eq_one_iff_adj.mpr (hw_adj n₁), h1.2.1, h1.1]; norm_cast; omega)
            have hw₂_p : w_seq n₂ ∈ pathSet G c (x 0) :=
              (mem_pathSet_iff_edist_add_eq hG hcx_lt).mpr
                (by rw [edist_eq_one_iff_adj.mpr (hw_adj n₂), h2.2.1, h2.1]; norm_cast; omega)
            exact hne (hw_inj (first_step_unique_in_pathSet_local hG (hw_adj n₁) (hw_adj n₂)
              hw₁_p hw₂_p))
        refine ⟨χ, ?_, (Formula.DividesOver.forksOver_instParam hdiv).of_imp fun x hx ↦ ?_⟩
        · rw [Theory.CompleteType.formula_mem_typeOf, hχ_real b]
          exact ⟨SimpleGraph.edist_comm.trans
              ((edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc (ℓ + 1)).mpr hb).1,
            SimpleGraph.edist_comm.trans ((edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG
              (Set.mem_insert w₀ C) ℓ).mpr hb').1⟩
        · have heq : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
          rw [heq] at hx ⊢; rw [Formula.realize_toAmbient, hχ_real] at hx
          rw [Formula.realize_instParam]
          exact (hφ_real (x 0) w₀ c).mpr ⟨hx.1, hx.2, edist_eq_one_iff_adj.mpr hadj⟩

/-- **Failure of $N$-dimensional asymptoticity for unbounded-degree high-girth families**: if a
family of nonempty finite `d(k)`-regular graphs `H k` has both `d(k) → ∞` and `egirth(H k) → ∞`
cofinitely, then `{H k}` is not an $N$-dimensional asymptotic class for any `N : ℕ`. -/
theorem not_isNDimAsymptoticClass_of_unbounded_deg {V : ℕ → Type*} [∀ k, Fintype (V k)]
    [∀ k, Nonempty (V k)] (H : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} (hreg : ∀ k, (H k).IsRegularOfDegree (d k))
    (hd : ∀ D₀ : ℕ, ∀ᶠ k in Filter.cofinite, D₀ ≤ d k)
    (hg : ∀ G₀ : ℕ, ∀ᶠ k in Filter.cofinite, (G₀ : ℕ∞) ≤ (H k).egirth) :
    let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
    ∀ N : ℕ, ¬ IsNDimAsymptoticClass Language.graph V N := by
  intro _ N hN
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ Filter.cofinite := hyperfilter_le_cofinite
  have hF : IsForestUltraproduct H d U := isForestUltraproduct_iff.mpr
    ⟨inferInstance, hreg, hU, fun D₀ ↦ hU (hd D₀), fun G₀ ↦ hU (hg G₀)⟩
  have hcard : ∀ M₀ : ℕ, ∀ᶠ k in Filter.cofinite, M₀ ≤ Fintype.card (V k) := fun M₀ ↦
    ((hd (M₀ + 1)).and (hg 3)).mono fun k ⟨hk_d, hk_g⟩ ↦ by
      have h3 : (2 * 1 + 1 : ℕ∞) ≤ (H k).egirth := le_trans (by norm_num) hk_g
      have hmoore := pow_sub_one_le_card_of_isRegularOfDegree_egirth (hreg k) h3
      simp only [pow_one] at hmoore; omega
  let M := (U : Filter ℕ).Product V; let G := ultraproductGraph H U
  have hmod : @Theory.Model Language.graph M G.structure T_infty := hF.model_T_infty
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hmod
  have _ : Nonempty M := ⟨(fun k ↦ Classical.arbitrary (V k) : M)⟩
  let a : M := Classical.arbitrary M
  have hconv : convClosure G ({a} : Set M) = {a} := by
    ext x; simp only [mem_convClosure_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, rfl, _, rfl, hx⟩ ↦ by simpa [pathSet_self hG] using hx,
      fun h ↦ ⟨a, rfl, a, rfl, by simp [pathSet_self hG, h]⟩⟩
  obtain ⟨b, hb⟩ := nonempty_avoidBranchSphere_of_infinite_neighborSet hG hinf
    (Set.finite_singleton a) a (N + 1)
  have hsu := @suRankGe_avoidBranchSphere_T_infty M _ G G.structure rfl hmod (N + 1)
    ({a} : Set M) (Set.finite_singleton a) hconv a (Set.mem_singleton a) b hb
  rw [structure_ultraproductGraph H U] at hsu
  exact not_suRankGe_succ_of_isNDimAsymptoticClass hN hcard U hU {a}
    ((Language.graph[[({a} : Set M)]].completeTheory M).typeOf ![b]) hsu

end AsymptoticClasses

end Papers.arxiv_2309_00991
