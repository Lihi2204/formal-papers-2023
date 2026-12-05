module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Yamada, "Wright's Strict
   Finitistic Logic in the Classical Metatheory: The Propositional Case", arXiv:2301.12070 (v1),
   https://arxiv.org/abs/2301.12070, DOI: https://doi.org/10.1007/s10992-022-09698-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12070.GenerationStructures
public import Papers.arxiv_2301_12070.KripkeContraction

/-!
# Source Discrepancy Witnesses and Repaired Equivalents

Formal counterexamples on genuine intended-domain models demonstrating five source statement
discrepancies in Yamada (2023) (`SF_Prop_26Dec2022.tex`, compiled
text before `\end{document}`), paired with direct invocations of the sharp repaired results:

1. **Embedding `W` into $S_\infty$**: arbitrary faithful
   substitutions do not yield an order-embedding $f_\sigma : W \hookrightarrow S_\infty$ preserving
   valuations: (a) an $\omega + 1$ `SFModel` (`WithTop ℕ` with empty valuation) satisfies every
   `SFModel` axiom yet cannot order-embed into `SInftyNode` (whose principal down-sets are finite);
   (b) even on a finite 2-node `SFModel` (`Bool`), a faithful substitution $\sigma$ mapping two
   distinct assertible variables with differing root truth values to the same verified equation
   precludes any valuation-preserving map into `SInftyNode`. Adding `(∀ k, (Set.Iic k).Finite)` and
   `Set.InjOn σ {p | W.Assertible (.var p)}` yields `exists_orderEmbedding_sInfty`.
2. **Copy models $W_S$**: an arbitrary
   $\sigma : \mathbb{N} \to \mathrm{Eq}$ fails the finite verification condition in $W_S$ (e.g.,
   constant $\sigma(p) \equiv (\overline{0} = \overline{0})$ on `SFinModel.twoNodeZeroEqZero` or
   `SFinModel.twoNodeChild`). Requiring `∀ t, {p | σ p ∈ t.eSet}.Finite` repairs
   `SFModel.copyOfSFin` / `SFModel.copyOfSInfty` and finite-support clipping recovers
   `conseq_iff_forall_subst_sInfty`.
3. **Contraction models $W \vert k \in \mathcal{W}_2$**:
   defining the carrier as $\{r, k\}$ with $r <' k$ degenerates to cardinality `1` (failing
   membership in $\mathcal{W}_2$) whenever $k = r \in K_A$ (e.g., `SFModel.twoNodeVarZero` at root
   `false` with $A = \bot$). Realizing `SFModel.contract` on `Bool` (`false < true`) makes
   `W.contract k` unconditionally a 2-node model (`SFModel.isTwoNode_contract`).
4. **Generation order and root validity**: the generation partial order `W₁ ≤ W₂` permits a later
   generation `W₂` to adjoin a new node strictly below `W₁.root`, so $R_G, r_G \Vvdash_G A$ does not
   imply $\Vvdash_G^V A$ (`GStructure.exists_forcesGen_root_not_valid`). Unconditionally validity
   equals forcing at all generation roots (`GStructure.valid_iff_forall_root_forces`), while the
   single-root characterization holds under `GStructure.HasSharedRoot`.
5. **$J \to G$ transformation $G_I \in \mathcal{G}$**: an arbitrary `I : JModel` need neither have
   finite principal down-sets (failing $W_u \in \mathcal{W}_{\mathrm{fin}}$, witnessed by
   `Errata.omegaPlusOneJModel` on `WithTop ℕ`) nor have countable carrier (failing $\mathcal{U}$
   countable, witnessed by `Errata.uncountableStarJModel` on `Errata.StarTree (ℕ → Bool)` whose
   principal down-sets all have size $\le 2$). Adding `[Countable I.carrier]` and
   `∀ u, (Set.Iic u).Finite` yields `JModel.toGStructure` and preserves full $\mathrm{IPC}$
   completeness (`forall_gStructure_valid_iff_intProvable`).

## Main declarations

- `Papers.arxiv_2301_12070.Errata.omegaPlusOneSFModel`,
  `Papers.arxiv_2301_12070.Errata.no_orderEmbedding_omegaPlusOneSFModel_sInfty`: `SFModel` on
  `WithTop ℕ` admitting no order-embedding into `SInftyNode`.
- `Papers.arxiv_2301_12070.Errata.twoNodeSplitVal`,
  `Papers.arxiv_2301_12070.Errata.constZeroTwoSubst`,
  `Papers.arxiv_2301_12070.Errata.isFaithful_twoNodeSplitVal_constZeroTwoSubst`,
  `Papers.arxiv_2301_12070.Errata.no_valuation_map_twoNodeSplitVal_constZeroTwoSubst`,
  `Papers.arxiv_2301_12070.Errata.not_forall_faithful_exists_orderEmbedding`: 2-node
  faithful substitution counterexample to the unguarded $W \hookrightarrow S_\infty$ construction.
- `Papers.arxiv_2301_12070.Errata.constZeroArithSubst`,
  `Papers.arxiv_2301_12070.Errata.twoNodeChild_constZero_infinite`,
  `Papers.arxiv_2301_12070.Errata.twoNodeZeroEqZero_constZero_infinite`,
  `Papers.arxiv_2301_12070.Errata.no_sfModel_copy_twoNodeZeroEqZero_constZero`: counterexample
  showing copy models fail finite verification without preimage finiteness.
- `Papers.arxiv_2301_12070.Errata.twoNodeVarZero_isContraction_bot_root`,
  `Papers.arxiv_2301_12070.Errata.card_pair_root_root`,
  `Papers.arxiv_2301_12070.Errata.contract_twoNodeVarZero_root_isTwoNode`: degeneracy of `{r, k}`
  at a valid contraction node $k = r$ and unconditional repair via `SFModel.contract`.
- `Papers.arxiv_2301_12070.Errata.gStructure_root_not_valid_witness`,
  `Papers.arxiv_2301_12070.Errata.gStructure_sharedRoot_valid_iff`: counterexample and repaired
  characterizations for generation-structure root validity.
- `Papers.arxiv_2301_12070.Errata.omegaPlusOneJModel`,
  `Papers.arxiv_2301_12070.Errata.omegaPlusOneJModel_infinite_Iic_top`: `JModel` whose principal
  down-set at `⊤` is infinite, violating `JModel.toGStructure`'s finite down-set hypothesis.
- `Papers.arxiv_2301_12070.Errata.uncountableStarJModel`,
  `Papers.arxiv_2301_12070.Errata.uncountableStarJModel_finite_Iic`,
  `Papers.arxiv_2301_12070.Errata.uncountableStarJModel_range_uncountable`: `JModel` with all
  principal down-sets finite ($\le 2$ nodes) whose induced family $\{W_u\}$ is uncountable.

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  - Discrepancy 1:
    `Errata.no_orderEmbedding_omegaPlusOneSFModel_sInfty`,
    `Errata.no_valuation_map_twoNodeSplitVal_constZeroTwoSubst`,
    `Errata.not_forall_faithful_exists_orderEmbedding`,
    `Errata.repaired_exists_orderEmbedding_sInfty`.
  - Discrepancy 2:
    `Errata.twoNodeZeroEqZero_constZero_infinite`,
    `Errata.no_sfModel_copy_twoNodeZeroEqZero_constZero`,
    `Errata.repaired_conseq_iff_forall_subst`.
  - Discrepancy 3: `Errata.card_pair_root_root`,
    `Errata.contract_twoNodeVarZero_root_isTwoNode`.
  - Discrepancy 4:
    `Errata.gStructure_root_not_valid_witness`, `Errata.gStructure_sharedRoot_valid_iff`,
    `Errata.gStructure_unconditional_valid_iff`.
  - Discrepancy 5:
    `Errata.omegaPlusOneJModel_infinite_Iic_top`, `Errata.uncountableStarJModel_range_uncountable`,
    `Errata.repaired_jModel_toGStructure_forces_iff`.

## Formalization Notes

See module docstrings above and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

namespace Errata

/-! ### Discrepancy 1: Faithful Embeddings $W \hookrightarrow S_\infty$ -/

/-- Genuine `SFModel` on `WithTop ℕ` (`0 < 1 < ... < ⊤`) with empty valuation `⊤ : UpperSet`. -/
def omegaPlusOneSFModel : SFModel where
  carrier := WithTop ℕ
  root := (0 : ℕ)
  root_le x := by
    cases x with
    | top => exact le_top
    | coe n => exact WithTop.coe_le_coe.mpr (Nat.zero_le n)
  tree_like := Order.IsForestPoset.of_linearOrder (WithTop ℕ)
  finite_branching k := by
    cases k with
    | top =>
      have hemp : {k' : WithTop ℕ | CovBy (⊤ : WithTop ℕ) k'} = ∅ := by
        ext k'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact absurd h.lt (not_lt_of_ge le_top)
      rw [hemp]
      exact Set.finite_empty
    | coe n =>
      refine (Set.finite_singleton ((n + 1 : ℕ) : WithTop ℕ)).subset fun k' hk' ↦ ?_
      cases k' with
      | top =>
        exfalso
        exact hk'.2 (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) (WithTop.coe_lt_top _)
      | coe m =>
        have hlt : n < m := WithTop.coe_lt_coe.mp hk'.lt
        have hle : m ≤ n + 1 := by
          by_contra hgt
          have h1 : ((n : ℕ) : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ) :=
            WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
          have h2 : ((n + 1 : ℕ) : WithTop ℕ) < ((m : ℕ) : WithTop ℕ) :=
            WithTop.coe_lt_coe.mpr (show n + 1 < m by omega)
          exact hk'.2 h1 h2
        have heq : m = n + 1 := by omega
        simp [heq]
  branch_countable B _ := B.to_countable
  val _ := ⊤
  finite_verif k := by
    have hemp : {p : ℕ | k ∈ (⊤ : UpperSet (WithTop ℕ))} = ∅ := by
      ext p
      simp [UpperSet.notMem_top]
    rw [hemp]
    exact Set.finite_empty
  atomic_prevalent _ := fun ⟨k, hk⟩ _ ↦ (UpperSet.notMem_top (a := k) hk).elim

/-- The principal down-set of `⊤` in `omegaPlusOneSFModel` is infinite. -/
theorem omegaPlusOneSFModel_infinite_Iic_top :
    (Set.Iic (⊤ : WithTop ℕ)).Infinite := by
  intro hfin
  have hinj :
      Function.Injective (fun n : ℕ ↦
        (⟨(n : WithTop ℕ), Set.mem_Iic.mpr le_top⟩ : Set.Iic (⊤ : WithTop ℕ))) :=
    fun m n h ↦ WithTop.coe_injective (congrArg Subtype.val h)
  have : Finite (Set.Iic (⊤ : WithTop ℕ)) := hfin
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- No order-embedding `f : omegaPlusOneSFModel.carrier ↪o SInftyNode` exists at all, despite
`omegaPlusOneSFModel` satisfying all defining axioms of `SFModel` and admitting an injective
faithful substitution. -/
theorem no_orderEmbedding_omegaPlusOneSFModel_sInfty :
    IsEmpty (omegaPlusOneSFModel.carrier ↪o SInftyNode) := by
  refine ⟨fun f ↦ ?_⟩
  let toW : ℕ → omegaPlusOneSFModel.carrier := fun n ↦ (n : WithTop ℕ)
  let topW : omegaPlusOneSFModel.carrier := (⊤ : WithTop ℕ)
  have hinj : Function.Injective
      (fun n : ℕ ↦
        (⟨f (toW n),
          Set.mem_Iic.mpr (f.monotone (show (n : WithTop ℕ) ≤ ⊤ from le_top))⟩ :
          Set.Iic (f topW))) :=
    fun m n h ↦ WithTop.coe_injective (f.injective (congrArg Subtype.val h))
  have : Finite (Set.Iic (f topW)) := SInftyNode.instFiniteIic (f topW)
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- Even on a finite 2-node `SFModel` (`Bool`), distinct assertible variables `0` and `1` can have
different root truth values (`false ∉ val 0`, `false ∈ val 1`). -/
def twoNodeSplitVal : SFModel :=
  SFModel.ofBoolValuation
    (fun p ↦ if p = 0 then UpperSet.Ici true else if p = 1 then ⊥ else ⊤)
    (fun b ↦ ({0, 1} : Finset ℕ).finite_toSet.subset fun p hp ↦ by
      by_cases h0 : p = 0
      · simp [h0]
      · by_cases h1 : p = 1
        · simp [h1]
        · exfalso; apply UpperSet.notMem_top (a := b); simp [h0, h1] at hp)
    (fun p ⟨b, hb⟩ ↦ by
      by_cases h0 : p = 0
      · simp [h0, UpperSet.mem_Ici_iff]
      · by_cases h1 : p = 1
        · simp [h1]
        · exfalso; apply UpperSet.notMem_top (a := b); simp [h0, h1] at hb)

/-- Non-injective substitution identifying variables `0` and `1` on $\overline{0} = \overline{0}$,
and mapping all other variables to $\overline{0} = S(\overline{0})$. -/
def constZeroTwoSubst (p : ℕ) : ArithEq :=
  if p ≤ 1 then ⟨.zero, .zero⟩ else ⟨.zero, .succ .zero⟩

/-- `constZeroTwoSubst` is faithful to `twoNodeSplitVal`. -/
theorem isFaithful_twoNodeSplitVal_constZeroTwoSubst :
    IsFaithful twoNodeSplitVal constZeroTwoSubst := by
  intro p
  by_cases h0 : p = 0
  · subst h0
    refine iff_of_true ⟨true, ?_⟩ ?_
    · change (true : Bool) ∈ UpperSet.Ici (true : Bool)
      exact UpperSet.mem_Ici_iff.mpr le_rfl
    · exact SInftyNode.assertible_var_iff.mpr (by simp [constZeroTwoSubst])
  · by_cases h1 : p = 1
    · subst h1
      refine iff_of_true ⟨true, ?_⟩ ?_
      · change (true : Bool) ∈ (⊥ : UpperSet Bool)
        exact Set.mem_univ (true : Bool)
      · exact SInftyNode.assertible_var_iff.mpr (by simp [constZeroTwoSubst])
    · have hp1 : ¬ p ≤ 1 := by omega
      refine iff_of_false ?_ ?_
      · rintro ⟨b, hb⟩
        have hb' : (b : Bool) ∈ (if p = 0 then UpperSet.Ici true else if p = 1 then ⊥ else ⊤) := hb
        simp only [h0, ↓reduceIte, h1] at hb'
        exact UpperSet.notMem_top (a := (b : Bool)) hb'
      · intro hS
        have hh := SInftyNode.assertible_var_iff.mp hS
        simp [constZeroTwoSubst, hp1] at hh

/-- Because `constZeroTwoSubst` maps both `0` and `1` to the same equation while `twoNodeSplitVal`
distinguishes `false ∈ val 1` from `false ∉ val 0`, no map `f : Bool → SInftyNode` can preserve
atomic truth under `constZeroTwoSubst`. -/
theorem no_valuation_map_twoNodeSplitVal_constZeroTwoSubst :
    ¬ ∃ f : twoNodeSplitVal.carrier → SInftyNode,
      ∀ p k, k ∈ twoNodeSplitVal.val p ↔ constZeroTwoSubst p ∈ (f k).eSet := by
  rintro ⟨f, hf⟩
  have hf0 : false ∉ twoNodeSplitVal.val 0 := by
    change ¬ (false : Bool) ∈ UpperSet.Ici (true : Bool)
    rw [UpperSet.mem_Ici_iff]
    decide
  have hf1 : false ∈ twoNodeSplitVal.val 1 := by
    change (false : Bool) ∈ (⊥ : UpperSet Bool)
    exact Set.mem_univ (false : Bool)
  have heq : constZeroTwoSubst 0 = constZeroTwoSubst 1 := by simp [constZeroTwoSubst]
  have hm1 : constZeroTwoSubst 1 ∈ (f false).eSet := (hf 1 false).mp hf1
  rw [← heq] at hm1
  exact hf0 ((hf 0 false).mpr hm1)

/-- Direct refutation of the unguarded $W \hookrightarrow S_\infty$ statement: faithfulness of
$\sigma$ alone does not guarantee an
order-embedding preserving atomic truth. -/
theorem not_forall_faithful_exists_orderEmbedding :
    ¬ ∀ (W : SFModel) (σ : ℕ → ArithEq), IsFaithful W σ →
      ∃ f : W.carrier ↪o SInftyNode, ∀ p k, k ∈ W.val p ↔ σ p ∈ (f k).eSet := by
  intro h
  obtain ⟨f, hf⟩ := h twoNodeSplitVal constZeroTwoSubst
    isFaithful_twoNodeSplitVal_constZeroTwoSubst
  exact no_valuation_map_twoNodeSplitVal_constZeroTwoSubst ⟨f, hf⟩

/-- Repaired invocation: under finite principal down-sets and injectivity on assertible variables,
every faithful substitution admits an order-embedding into $S_\infty$ preserving all forcing. -/
theorem repaired_exists_orderEmbedding_sInfty {W : SFModel} {σ : ℕ → ArithEq}
    (hσ : IsFaithful W σ) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    (hinj : Set.InjOn σ {p : ℕ | W.Assertible (.var p)}) :
    ∃ f : W.carrier ↪o SInftyNode, ∀ k A, W.Forces k A ↔ (f k).Forces (ClForm.subst σ A) :=
  hσ.exists_orderEmbedding_forces_iff hIic hinj

/-! ### Discrepancy 2: Copy Models $W_S$ Without Finite Preimage Guard -/

/-- Constant substitution mapping every variable to $\overline{0} = \overline{0}$. -/
def constZeroArithSubst (_ : ℕ) : ArithEq := ⟨.zero, .zero⟩

/-- In $S_\infty$ at `SFinModel.twoNodeChild`, the preimage of verified equations under
`constZeroArithSubst` is `Set.univ`, violating the finite verification condition required for $W_S$.
-/
theorem twoNodeChild_constZero_infinite :
    {p : ℕ | constZeroArithSubst p ∈ SFinModel.twoNodeChild.eSet}.Infinite := by
  have hmem : ArithEq.mk .zero .zero ∈ SFinModel.twoNodeChild.eSet := by decide
  have heq : {p : ℕ | constZeroArithSubst p ∈ SFinModel.twoNodeChild.eSet} = Set.univ := by
    ext p
    simp [constZeroArithSubst, hmem]
  rw [heq]
  exact Set.infinite_univ

/-- In the finite arithmetic model `SFinModel.twoNodeZeroEqZero`, the preimage at `twoNodeChild`
under `constZeroArithSubst` is infinite, so the naive copy valuation violates finite verification.
-/
theorem twoNodeZeroEqZero_constZero_infinite :
    SFinModel.twoNodeChild ∈ SFinModel.twoNodeZeroEqZero.nodes ∧
      {p : ℕ | constZeroArithSubst p ∈ SFinModel.twoNodeChild.eSet}.Infinite :=
  ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), twoNodeChild_constZero_infinite⟩

/-- Direct refutation of the unguarded copy-model construction: on `SFinModel.twoNodeZeroEqZero`
under
`constZeroArithSubst`, no `SFModel` on `SFinModel.twoNodeZeroEqZero.nodes` can satisfy
`e t ∈ W.val p ↔ constZeroArithSubst p ∈ t.1.eSet`. -/
theorem no_sfModel_copy_twoNodeZeroEqZero_constZero :
    ¬ ∃ (W : SFModel) (e : SFinModel.twoNodeZeroEqZero.nodes ≃ W.carrier),
      ∀ p (t : SFinModel.twoNodeZeroEqZero.nodes),
        e t ∈ W.val p ↔ constZeroArithSubst p ∈ t.1.eSet := by
  rintro ⟨W, e, hW⟩
  let child : SFinModel.twoNodeZeroEqZero.nodes :=
    ⟨SFinModel.twoNodeChild, twoNodeZeroEqZero_constZero_infinite.1⟩
  have hsub : {p : ℕ | constZeroArithSubst p ∈ SFinModel.twoNodeChild.eSet} ⊆
      {p : ℕ | e child ∈ W.val p} := fun p hp ↦ (hW p child).mpr hp
  exact twoNodeChild_constZero_infinite ((W.finite_verif (e child)).subset hsub)

/-- Repaired invocation: copy models `copyOfSFin` / `copyOfSInfty` require
`∀ t, {p | σ p ∈ t.eSet}.Finite`, and finite-support clipping recovers full equivalence between
$\mathcal{W}$ and $\mathcal{S}$. -/
theorem repaired_conseq_iff_forall_subst {Γ Δ : Finset SFForm} :
    SFConseq Γ Δ ↔
      ∀ σ : ℕ → ArithEq,
        SInftyNode.Conseq (Γ.image (ClForm.subst σ)) (Δ.image (ClForm.subst σ)) ∧
        ∀ S : SFinModel, S.Conseq (Γ.image (ClForm.subst σ)) (Δ.image (ClForm.subst σ)) :=
  conseq_iff_forall_subst_sFin_and_sInfty

/-! ### Discrepancy 3: Contraction Set `{r, k}` Degeneracy at `k = r` -/

/-- In `twoNodeVarZero`, the root `false` is already a valid contraction node for `IntFormula.bot`.
-/
theorem twoNodeVarZero_isContraction_bot_root :
    SFModel.twoNodeVarZero.IsContractionNode .bot SFModel.twoNodeVarZero.root := by
  intro p hp
  simp at hp

/-- At any contraction node equal to the root (such as `twoNodeVarZero.root` for `.bot`), the set
`{r, k}` has cardinality `1` rather than `2`, and fails irreflexivity `r <' k`. -/
theorem card_pair_root_root (W : SFModel) :
    Nat.card ({W.root, W.root} : Set W.carrier) = 1 ∧ ¬ W.root < W.root :=
  ⟨by rw [Set.pair_eq_singleton]; simp, lt_irrefl _⟩

/-- Repaired invocation: `SFModel.contract W k` on `Bool` (`false < true`) is unconditionally a
2-node strict finitistic model even when `k = W.root`. -/
theorem contract_twoNodeVarZero_root_isTwoNode :
    (SFModel.twoNodeVarZero.contract SFModel.twoNodeVarZero.root).IsTwoNode :=
  SFModel.isTwoNode_contract _ _

/-! ### Discrepancy 4: Generation Order and Root Validity -/

/-- Witness showing that without shared roots across generations, forcing at `(G.root, G.root.root)`
does not imply global validity `G.Valid`. -/
theorem gStructure_root_not_valid_witness :
    ∃ (G : GStructure) (A : SFForm), G.ForcesGen G.root G.root.root A ∧ ¬ G.Valid A :=
  GStructure.exists_forcesGen_root_not_valid

/-- Unconditional root validity characterization: `G.Valid A` holds iff every generation `W` in
`G.models` forces `A` at its own root `W.root`. -/
theorem gStructure_unconditional_valid_iff (G : GStructure) (A : SFForm) :
    G.Valid A ↔ ∀ W ∈ G.models, G.ForcesGen W W.root A :=
  G.valid_iff_forall_root_forces

/-- Under `GStructure.HasSharedRoot`, validity in `G` reduces to forcing at `(G.root, G.root.root)`.
-/
theorem gStructure_sharedRoot_valid_iff {G : GStructure} (hr : G.HasSharedRoot) (A : SFForm) :
    G.Valid A ↔ G.ForcesGen G.root G.root.root A :=
  hr.valid_iff_root_forces

/-! ### Discrepancy 5: Countability and Finite Principal Down-Sets in $J \to G$ -/

/-- Genuine `JModel` on `WithTop ℕ` with empty valuation (`⊤ : UpperSet`), failing finite principal
down-sets at `⊤`. -/
def omegaPlusOneJModel : JModel where
  carrier := WithTop ℕ
  root := (0 : ℕ)
  root_le x := by
    cases x with
    | top => exact le_top
    | coe n => exact WithTop.coe_le_coe.mpr (Nat.zero_le n)
  tree_like := Order.IsForestPoset.of_linearOrder (WithTop ℕ)
  val _ := ⊤
  finite_verif k := by
    have hemp : {p : ℕ | k ∈ (⊤ : UpperSet (WithTop ℕ))} = ∅ := by
      ext p
      simp [UpperSet.notMem_top]
    rw [hemp]
    exact Set.finite_empty

/-- `omegaPlusOneJModel` has an infinite principal down-set at `⊤`, violating the finite
down-set hypothesis of `JModel.toGStructure` and preventing $K_\top = \{U' \mid U' \le \top\}$
from forming the node finset of any finite `EmbeddedSFModel`. -/
theorem omegaPlusOneJModel_infinite_Iic_top :
    (Set.Iic ((⊤ : WithTop ℕ) : omegaPlusOneJModel.carrier)).Infinite ∧
      (¬ ∀ u : omegaPlusOneJModel.carrier, (Set.Iic u).Finite) ∧
      ¬ ∃ W : EmbeddedSFModel omegaPlusOneJModel.carrier,
        (W.nodes : Set omegaPlusOneJModel.carrier) =
          Set.Iic ((⊤ : WithTop ℕ) : omegaPlusOneJModel.carrier) :=
  ⟨omegaPlusOneSFModel_infinite_Iic_top,
    fun h ↦ omegaPlusOneSFModel_infinite_Iic_top (h (⊤ : WithTop ℕ)),
    fun ⟨W, hW⟩ ↦ omegaPlusOneSFModel_infinite_Iic_top (hW ▸ W.nodes.finite_toSet)⟩

/-- Flat rooted star poset over `α`: a root node `.root` lying below pairwise incomparable leaf
nodes `.leaf a`. -/
inductive StarTree (α : Type) : Type
  /-- Root node of the star poset. -/
  | root : StarTree α
  /-- Leaf node indexed by `a : α`. -/
  | leaf (a : α) : StarTree α

/-- Partial order on `StarTree α` with `.root` as minimum and all leaves mutually incomparable. -/
instance StarTree.instPartialOrder (α : Type) : PartialOrder (StarTree α) where
  le x y := x = .root ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact hyz
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl
    · rcases hyx with rfl | h
      · rfl
      · exact h.symm
    · rfl

@[simp] lemma StarTree.le_iff {α : Type} {x y : StarTree α} :
    x ≤ y ↔ x = .root ∨ x = y := Iff.rfl

/-- Genuine `JModel` on `StarTree (ℕ → Bool)` with `.root` strictly below every incomparable leaf
`.leaf f` and empty valuation `⊤ : UpperSet`. Every principal down-set has size $\le 2$, yet the
carrier is uncountable. -/
noncomputable def uncountableStarJModel : JModel where
  carrier := StarTree (ℕ → Bool)
  root := .root
  root_le _ := StarTree.le_iff.mpr (Or.inl rfl)
  tree_like := by
    refine Order.isForestPoset_iff.mpr ?_
    rintro x y z hxz hyz
    rcases StarTree.le_iff.mp hxz with rfl | rfl
    · exact Or.inl (StarTree.le_iff.mpr (Or.inl rfl))
    · rcases StarTree.le_iff.mp hyz with rfl | hzy
      · exact Or.inr (StarTree.le_iff.mpr (Or.inl rfl))
      · exact Or.inl (StarTree.le_iff.mpr (Or.inr hzy.symm))
  val _ := ⊤
  finite_verif k := by
    have hemp : {p : ℕ | k ∈ (⊤ : UpperSet (StarTree (ℕ → Bool)))} = ∅ := by
      ext p
      simp [UpperSet.notMem_top]
    rw [hemp]
    exact Set.finite_empty

/-- Every principal down-set in `uncountableStarJModel` is finite (cardinality at most `2`). -/
theorem uncountableStarJModel_finite_Iic (u : StarTree (ℕ → Bool)) :
    (Set.Iic u).Finite := by
  classical
  refine ({StarTree.root, u} : Finset (StarTree (ℕ → Bool))).finite_toSet.subset fun x hx ↦ ?_
  rcases StarTree.le_iff.mp hx with rfl | rfl <;> simp

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro hcnt
  obtain ⟨g, hg⟩ := @exists_surjective_nat (ℕ → Bool) ⟨fun _ ↦ false⟩ hcnt
  let d : ℕ → Bool := fun n ↦ !(g n n)
  obtain ⟨n, hn⟩ := hg d
  have h1 := congrFun hn n
  dsimp [d] at h1
  cases hgnn : g n n <;> simp [hgnn] at h1

/-- Despite every induced model `W_u` belonging to $\mathcal{W}_{\mathrm{fin}}$
(`uncountableStarJModel_finite_Iic`), the induced collection $\mathcal{U} = \{W_u \mid u \in U^*\}$
is uncountable, violating the countability condition of `GStructure`. -/
theorem uncountableStarJModel_range_uncountable :
    ¬ (Set.range fun u : StarTree (ℕ → Bool) ↦
      uncountableStarJModel.toEmbeddedSFModel u
        (uncountableStarJModel_finite_Iic u)).Countable := by
  intro hcnt
  have hsub : Countable (Set.range fun u : StarTree (ℕ → Bool) ↦
      uncountableStarJModel.toEmbeddedSFModel u (uncountableStarJModel_finite_Iic u)) :=
    hcnt.to_subtype
  let emb : (ℕ → Bool) →
      (Set.range fun u : StarTree (ℕ → Bool) ↦
        uncountableStarJModel.toEmbeddedSFModel u (uncountableStarJModel_finite_Iic u)) :=
    fun f ↦ ⟨uncountableStarJModel.toEmbeddedSFModel (StarTree.leaf f)
      (uncountableStarJModel_finite_Iic (StarTree.leaf f)), ⟨StarTree.leaf f, rfl⟩⟩
  have hinj : Function.Injective emb := fun f₁ f₂ heq ↦ by
    have h1 := JModel.toEmbeddedSFModel_injective uncountableStarJModel
      uncountableStarJModel_finite_Iic (congrArg Subtype.val heq)
    exact StarTree.leaf.inj h1
  exact not_countable_nat_to_bool hinj.countable

/-- Repaired invocation: when `Countable I.carrier` and `∀ u, (Set.Iic u).Finite`, `I.toGStructure`
belongs to $\mathcal{G}$ and preserves intuitionistic forcing at every world. -/
theorem repaired_jModel_toGStructure_forces_iff (I : JModel) [Countable I.carrier]
    (hIic : ∀ u : I.carrier, (Set.Iic u).Finite) (u : I.carrier) (A : SFForm) :
    IntFormula.Forces I.val u A ↔
      (I.toGStructure hIic).ForcesGen (I.toEmbeddedSFModel u (hIic u)) u A :=
  I.forces_toGStructure_iff hIic u A

end Errata

end Papers.arxiv_2301_12070
