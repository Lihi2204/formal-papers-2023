module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11634.CardinalDivision
public import Papers.arxiv_2309_11634.ZFReductions
public import Papers.arxiv_2309_11634.ZFShoeDivision
public import Papers.arxiv_2309_11634.SymmetricIndependence

/-!
# Main Synthesis Theorems for `arXiv:2309.11634`

Synthesizes the full formalization of Patrick Lutz, *"Conway and Doyle Can Divide by Three,
But I Can't"* (`arXiv:2309.11634`, DOI `10.1007/s00283-023-10296-0`):

- **Theorem 2 (`not_sockDivision_symSubmodel`, `not_provable_sockDivision`,
  `not_mulEqRepeatedAdd_symSubmodel`, `not_provable_mulEqRepeatedAdd`)**: for any `n > 1`,
  sock division by `n` (and multiplication by `n` equaling repeated addition of `n`) fails in
  Cohen's symmetric model `symSubmodel n M₀ G` and is unprovable in `zfTheory`.
- **Theorem 3 (`zf_sockDivision_iff_mulEqRepeatedAdd`, `provable_sockDivision_iff_mulEqRepeatedAdd`,
  `provable_sockDivision_iff_mulEqRepeatedAdd_omega`)**: for any `n ≥ 1`, `zfTheory` proves the
  full biconditional between sock division by `n` and multiplication as repeated addition of `n`.
- **Base cases (`n = 1`) and open questions (`allSockBundlesTrivializable_one`,
  `sockGeometryQuestion_one`, `sockGeometryQuestionZF_one`, `divisibilityQuestion_one`,
  `divisibilityQuestionZF_one`)**.
- **Sharpness and consistency witnesses (`not_provable_shoeDivision_zero`,
  `not_provable_sockDivision_zero`, `zfTheory_satisfiable`, `exists_symSubmodel_models_zfTheory`,
  `nondegenerate_sockBundle_and_divisible_witness`)**.

## Source correspondence

- `conway_dividing.tex`:
  - Theorem 1 (`thm-shoe_division`, lines 55–58): `not_provable_shoeDivision_zero` (sharpness).
  - §2 (line 109): `allSockBundlesTrivializable_one`, `sockGeometryQuestion_one`,
    `sockGeometryQuestionZF_one`, `divisibilityQuestion_one`, `divisibilityQuestionZF_one`.
  - Theorem 2 (`thm-sock_division`, lines 111–114): `not_sockDivision_symSubmodel`,
    `not_provable_sockDivision`.
  - Theorem 3 (`thm-sock_multiplication`, lines 196–199): `zf_sockDivision_iff_mulEqRepeatedAdd`,
    `provable_sockDivision_iff_mulEqRepeatedAdd`,
    `provable_sockDivision_iff_mulEqRepeatedAdd_omega`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

universe u

/-! ### 1. Theorem 2: Unprovability of Sock Division for `n > 1` -/

/-- For `1 < n`, sock division by `n` fails in the hereditarily symmetric submodel
`symSubmodel n M₀ G`. -/
theorem not_sockDivision_symSubmodel {n : ℕ} (hn : 1 < n) {M₀ : ZFClass.{0}}
    (hZF : M₀.IsZFModel) (hM₀cnt : M₀.Countable) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    ¬ (ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0}) ⊨
        sockDivisionSentence n) := by
  intro hsock
  let S := ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})
  have hMod : S ⊨ zfTheory := symSubmodel_models_zfTheory hZF hG
  have hNe : Nonempty S :=
    ⟨⟨∅, checkName_mem_symSubmodel hZF hG hZF.isRudimentaryClosed.empty_mem⟩⟩
  have himp := (provable_sockDivision_imp_countableChoice
    (by omega : 1 ≤ n)).models.realize_sentence S
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp] at himp
  exact not_countableChoiceForSize_symSubmodel hn hZF hM₀cnt hG (himp hsock)

/-- **Theorem 2** (`thm-sock_division` in Lutz 2023): for every `n > 1`, the principle of sock
division by `n` is not provable in `zfTheory`. -/
theorem not_provable_sockDivision {n : ℕ} (hn : 1 < n) :
    ¬ Theory.Provable zfTheory (sockDivisionSentence n) := fun hsock ↦
  not_provable_countableChoiceForSize hn
    (.mp (provable_sockDivision_imp_countableChoice (by omega : 1 ≤ n)) hsock)

/-- For `1 < n`, `mulEqRepeatedAddSentence n` fails in `symSubmodel n M₀ G`. -/
theorem not_mulEqRepeatedAdd_symSubmodel {n : ℕ} (hn : 1 < n) {M₀ : ZFClass.{0}}
    (hZF : M₀.IsZFModel) (hM₀cnt : M₀.Countable) {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    ¬ (ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0}) ⊨
        mulEqRepeatedAddSentence n) := by
  intro hmul
  let S := ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0})
  have hMod : S ⊨ zfTheory := symSubmodel_models_zfTheory hZF hG
  have hNe : Nonempty S :=
    ⟨⟨∅, checkName_mem_symSubmodel hZF hG hZF.isRudimentaryClosed.empty_mem⟩⟩
  have himp := (provable_mulEqRepeatedAdd_imp_sockDivision
    (by omega : 1 ≤ n)).models.realize_sentence S
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp] at himp
  exact not_sockDivision_symSubmodel hn hZF hM₀cnt hG (himp hmul)

/-- For every `n > 1`, `mulEqRepeatedAddSentence n` is not provable in `zfTheory`. -/
theorem not_provable_mulEqRepeatedAdd {n : ℕ} (hn : 1 < n) :
    ¬ Theory.Provable zfTheory (mulEqRepeatedAddSentence n) := fun hmul ↦
  not_provable_sockDivision hn
    (.mp (provable_mulEqRepeatedAdd_imp_sockDivision (by omega : 1 ≤ n)) hmul)

/-! ### 2. Theorem 3: Syntactic Biconditional in `zfTheory` -/

/-- **Theorem 3** (`thm-sock_multiplication`, semantic internal form): inside any model of
`zfTheory`, for every nonzero finite ordinal `nM`, sock division by `nM` holds iff multiplication by
`nM` equals repeated addition of `nM`. -/
theorem zf_sockDivision_iff_mulEqRepeatedAdd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ zfTheory] {nM : M} (hn : IsFiniteOrdinalM nM) (hne : ¬ EmptyM nM) :
    sockDivisionAtFormula.Realize Empty.elim ![nM] ↔
      mulEqRepeatedAddAtFormula.Realize Empty.elim ![nM] :=
  ⟨zf_sockDivision_imp_mulEqRepeatedAdd nM, zf_mulEqRepeatedAdd_imp_sockDivision hn hne⟩

/-- **Theorem 3** (`thm-sock_multiplication` in Lutz 2023): for every `n ≥ 1`, `zfTheory` proves
the equivalence `sockDivisionSentence n ⇔ mulEqRepeatedAddSentence n`. -/
theorem provable_sockDivision_iff_mulEqRepeatedAdd {n : ℕ} (hn : 1 ≤ n) :
    Theory.Provable zfTheory (sockDivisionSentence n ⇔ mulEqRepeatedAddSentence n) := by
  refine (Theory.provable_iff_models zfTheory _).mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff]
  have hf := (provable_sockDivision_imp_mulEqRepeatedAdd n).models.realize_sentence M
  have hb := (provable_mulEqRepeatedAdd_imp_sockDivision hn).models.realize_sentence M
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp] at hf hb
  exact ⟨hf, hb⟩

/-- Universal internal `ω`-form of **Theorem 3** (`thm-sock_multiplication`): `zfTheory` proves
that for every nonzero `n ∈ ω`, sock division by `n` holds iff multiplication by `n` equals
repeated addition of `n`. -/
theorem provable_sockDivision_iff_mulEqRepeatedAdd_omega :
    Theory.Provable zfTheory
      (∀' ((isFiniteOrdinalFormula ⊓ ∼isEmptyFormula) ⟹
        (sockDivisionAtFormula ⇔ mulEqRepeatedAddAtFormula))) := by
  refine (Theory.provable_iff_models zfTheory _).mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
  intro nM
  have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have hsnoc : Fin.snoc (default : Fin 0 → M) nM = ![nM] := by ext i; fin_cases i; rfl
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_iff, hdef, hsnoc]
  intro ⟨hn, hne⟩
  have hfin : IsFiniteOrdinalM nM := (isFiniteOrdinalM_def nM).mpr hn
  have hne' : ¬ EmptyM nM := fun he ↦ hne ((realize_isEmptyFormula_iff nM).mpr
    (fun z hz ↦ (emptyM_iff nM).mp he z ((relMem_iff z nM).mpr hz)))
  exact zf_sockDivision_iff_mulEqRepeatedAdd hfin hne'

/-! ### 3. Base Cases (`n = 1`) for Sock Geometry and Divisibility Questions -/

/-- Every `1`-sock bundle is trivializable (type-level §2 base case). -/
theorem allSockBundlesTrivializable_one : AllSockBundlesTrivializable.{u} 1 := by
  intro A B
  let toFin : B.TotalSpace → A × Fin 1 := fun x ↦ (B.proj x, 0)
  let ofFin : A × Fin 1 → B.TotalSpace := fun ⟨a, _⟩ ↦
    let e := Classical.choice (B.fiber_card a)
    ⟨(e.symm 0).1, Set.mem_iUnion.mpr ⟨a, (e.symm 0).2⟩⟩
  refine SockBundle.trivializable_iff.mpr ⟨{
    toFun := toFin
    invFun := ofFin
    left_inv := fun x ↦ by
      dsimp only [toFin, ofFin]
      let e := Classical.choice (B.fiber_card (B.proj x))
      have h0 : e ⟨x.1, B.mem_fiber_proj x⟩ = 0 := Subsingleton.elim _ _
      refine Subtype.ext ?_
      dsimp only
      exact (congrArg Subtype.val (e.eq_symm_apply.mpr h0)).symm
    right_inv := fun ⟨a, _⟩ ↦ by
      dsimp only [toFin, ofFin]
      let e := Classical.choice (B.fiber_card a)
      exact Prod.ext (B.proj_eq_iff.mpr (e.symm 0).2) (Subsingleton.elim _ _) },
    fun _ ↦ rfl⟩

/-- Type-level `n = 1` answer to Question `q:sock_geometry`. -/
theorem sockGeometryQuestion_one : SockGeometryQuestion.{u} 1 :=
  fun _ ↦ allSockBundlesTrivializable_one

/-- Syntactic `n = 1` answer to Question `q:sock_geometry` in `zfTheory`. -/
theorem sockGeometryQuestionZF_one : SockGeometryQuestionZF 1 := by
  rw [sockGeometryQuestionZF_def]
  refine (Theory.provable_iff_models zfTheory _).mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
  intro _
  exact provable_allSockBundlesTrivializable_one.models.realize_sentence M

/-- Type-level `n = 1` answer to Question `q:divisibility`. -/
theorem divisibilityQuestion_one : DivisibilityQuestion.{u} 1 :=
  fun _ ↦ sockDivision_one

/-- Syntactic `n = 1` answer to Question `q:divisibility` in `zfTheory`. -/
theorem divisibilityQuestionZF_one : DivisibilityQuestionZF 1 := by
  rw [divisibilityQuestionZF_def]
  refine (Theory.provable_iff_models zfTheory _).mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
  intro _
  exact provable_sockDivision_one.models.realize_sentence M

/-! ### 4. Sharpness and Consistency Witnesses -/

private lemma zfset_not_relMem_empty (z : ZFSet.{0}) : ¬ RelMem z (∅ : ZFSet.{0}) := fun hz ↦
  ZFSet.notMem_empty z ((relMem_zfset_iff z ∅).mp hz)

private lemma zfset_natM_zero : NatM 0 (∅ : ZFSet.{0}) :=
  (natM_zero_iff ∅).mpr ((emptyM_iff ∅).mpr zfset_not_relMem_empty)

private lemma zfset_prodM_empty (A : ZFSet.{0}) : ProdM A (∅ : ZFSet.{0}) (∅ : ZFSet.{0}) :=
  (prodM_iff A ∅ ∅).mpr
    ⟨fun _ _ b hb ↦ (zfset_not_relMem_empty b hb).elim,
     fun z hz ↦ (zfset_not_relMem_empty z hz).elim⟩

private lemma zfset_equinM_empty : EquinM (∅ : ZFSet.{0}) (∅ : ZFSet.{0}) :=
  (equinM_iff ∅ ∅).mpr ⟨∅, (bijectionM_iff ∅ ∅ ∅).mpr
    ⟨(funcOnM_iff ∅ ∅ ∅).mpr
      ⟨fun _ hp ↦ (zfset_not_relMem_empty _ hp).elim,
       fun _ ha ↦ (zfset_not_relMem_empty _ ha).elim,
       fun _ ha ↦ (zfset_not_relMem_empty _ ha).elim⟩,
     fun _ ha₁ ↦ (zfset_not_relMem_empty _ ha₁).elim,
     fun _ hb ↦ (zfset_not_relMem_empty _ hb).elim⟩⟩

private lemma zfset_not_equinM_singleton_empty :
    ¬ EquinM ({∅} : ZFSet.{0}) (∅ : ZFSet.{0}) := by
  intro h
  obtain ⟨f, hf⟩ := (equinM_iff {∅} ∅).mp h
  obtain ⟨b, hb, _⟩ :=
    ((funcOnM_iff {∅} ∅ f).mp ((bijectionM_iff {∅} ∅ f).mp hf).1).2.1 ∅
      ((relMem_zfset_iff _ _).mpr (ZFSet.mem_singleton.mpr rfl))
  exact zfset_not_relMem_empty b hb

/-- Sharpness of Theorem 1: `zfTheory` does not prove `shoeDivisionSentence 0`. -/
theorem not_provable_shoeDivision_zero :
    ¬ Theory.Provable zfTheory (shoeDivisionSentence 0) := by
  intro hProv
  have hZF : ZFSet.{0} ⊨ zfTheory := zfSet_models_zfTheory.{0}
  have hMod : ZFSet.{0} ⊨ shoeDivisionSentence 0 :=
    hProv.models.realize_sentence ZFSet.{0}
  exact zfset_not_equinM_singleton_empty <|
    (realize_shoeDivisionSentence_iff ZFSet.{0} 0).mp hMod ∅ zfset_natM_zero {∅} ∅ ∅ ∅
      (zfset_prodM_empty {∅}) (zfset_prodM_empty ∅) zfset_equinM_empty

/-- Sharpness of sock division: `zfTheory` does not prove `sockDivisionSentence 0`. -/
theorem not_provable_sockDivision_zero :
    ¬ Theory.Provable zfTheory (sockDivisionSentence 0) := by
  intro hProv
  have hZF : ZFSet.{0} ⊨ zfTheory := zfSet_models_zfTheory.{0}
  have hMod : ZFSet.{0} ⊨ sockDivisionSentence 0 :=
    hProv.models.realize_sentence ZFSet.{0}
  let p0 : ZFSet.{0} := ZFSet.pair ∅ ∅
  have hp0 : PairM (∅ : ZFSet.{0}) (∅ : ZFSet.{0}) p0 :=
    (pairM_iff ∅ ∅ p0).mpr ⟨{∅}, {∅, ∅},
      fun z ↦ by simp [relMem_zfset_iff],
      fun z ↦ by simp [relMem_zfset_iff],
      fun z ↦ by simp [p0, ZFSet.pair, relMem_zfset_iff]⟩
  let X : ZFSet.{0} := {p0}
  have hHasX {a x : ZFSet.{0}} (h : HasPairM X a x) : a = ∅ ∧ x = ∅ := by
    obtain ⟨p, hp, hkp⟩ := (hasPairM_iff X a x).mp h
    have hpEq : p = p0 := ZFSet.mem_singleton.mp ((relMem_zfset_iff _ _).mp hp)
    exact zf_pair_inj (hpEq ▸ hkp) hp0
  have hBX : SockBundleM (∅ : ZFSet.{0}) ({∅} : ZFSet.{0}) X :=
    (sockBundleM_iff ∅ {∅} X).mpr
      ⟨fun p hp ↦ ⟨∅, (relMem_zfset_iff _ _).mpr (ZFSet.mem_singleton.mpr rfl), ∅,
          (ZFSet.mem_singleton.mp ((relMem_zfset_iff _ _).mp hp)) ▸ hp0⟩,
       fun a ha ↦ by
          obtain rfl : a = ∅ := ZFSet.mem_singleton.mp ((relMem_zfset_iff _ _).mp ha)
          exact ⟨∅, (hasPairM_iff X ∅ ∅).mpr
            ⟨p0, (relMem_zfset_iff _ _).mpr (ZFSet.mem_singleton.mpr rfl), hp0⟩⟩,
       fun _ _ x₁ x₂ h1 h2 ↦ (hHasX h1).2.trans (hHasX h2).2.symm,
       fun a₁ ha₁ a₂ ha₂ hne ↦ by
          obtain rfl : a₁ = ∅ := ZFSet.mem_singleton.mp ((relMem_zfset_iff _ _).mp ha₁)
          obtain rfl : a₂ = ∅ := ZFSet.mem_singleton.mp ((relMem_zfset_iff _ _).mp ha₂)
          exact (hne rfl).elim,
       fun _ _ x h ↦ (hHasX h).2 ▸ zfset_equinM_empty⟩
  have hBY : SockBundleM (∅ : ZFSet.{0}) (∅ : ZFSet.{0}) (∅ : ZFSet.{0}) :=
    (sockBundleM_iff ∅ ∅ ∅).mpr
      ⟨fun p hp ↦ (zfset_not_relMem_empty p hp).elim,
       fun a ha ↦ (zfset_not_relMem_empty a ha).elim,
       fun a ha ↦ (zfset_not_relMem_empty a ha).elim,
       fun a₁ ha₁ ↦ (zfset_not_relMem_empty a₁ ha₁).elim,
       fun a ha ↦ (zfset_not_relMem_empty a ha).elim⟩
  have hUX : FamilyUnionM ({∅} : ZFSet.{0}) X (∅ : ZFSet.{0}) :=
    (familyUnionM_iff {∅} X ∅).mpr fun z ↦
      ⟨fun hz ↦ (zfset_not_relMem_empty z hz).elim,
       fun ⟨_, _, x, hax, hzx⟩ ↦ (zfset_not_relMem_empty z ((hHasX hax).2 ▸ hzx)).elim⟩
  have hUY : FamilyUnionM (∅ : ZFSet.{0}) (∅ : ZFSet.{0}) (∅ : ZFSet.{0}) :=
    (familyUnionM_iff ∅ ∅ ∅).mpr fun z ↦
      ⟨fun hz ↦ (zfset_not_relMem_empty z hz).elim,
       fun ⟨a, ha, _⟩ ↦ (zfset_not_relMem_empty a ha).elim⟩
  exact zfset_not_equinM_singleton_empty <|
    (realize_sockDivisionSentence_iff ZFSet.{0} 0).mp hMod ∅ zfset_natM_zero {∅} ∅ X ∅ ∅ ∅
      hBX hBY hUX hUY zfset_equinM_empty

/-- Non-vacuity of `zfTheory`: `zfTheory` is satisfiable (modeled by `ZFSet.{0}`). -/
theorem zfTheory_satisfiable : zfTheory.IsSatisfiable := by
  rw [Theory.isSatisfiable_iff_not_provable_bot]
  intro hBot
  have hZF : ZFSet.{0} ⊨ zfTheory := zfSet_models_zfTheory.{0}
  exact hBot.models.realize_sentence ZFSet.{0}

/-- Non-vacuity of Cohen's symmetric model construction: for every `n : ℕ`, there exists a
countable transitive `ZF`-model `M₀` and an `M₀`-generic filter `G` on `cohenSocksPoset n` such
that `symSubmodel n M₀ G` models `zfTheory`. -/
theorem exists_symSubmodel_models_zfTheory (n : ℕ) :
    ∃ (M₀ : ZFClass.{0}) (G : Set ZFSet.{0}),
      M₀.IsZFModel ∧ M₀.Countable ∧
        M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G ∧
        ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0}) ⊨ zfTheory := by
  obtain ⟨M₀, _, _, hZFC, hcnt⟩ := exists_countable_transitive_isZFCModel
  obtain ⟨G, _, hG⟩ := ZFClass.exists_isGenericFilter_of_countable hcnt
    (isZFForcingPoset_cohenSocks n) (isZFForcingPoset_cohenSocks n).1
  exact ⟨(M₀ : ZFClass.{0}), G, hZFC.isZFModel, hcnt, hG,
    symSubmodel_models_zfTheory hZFC.isZFModel hG⟩

/-- Non-degenerate type-level joint witness: the trivial `3`-sock bundle over `ℕ` is trivializable
and exhibits both strong and weak `3`-divisibility of `ℕ × Fin 3`. -/
theorem nondegenerate_sockBundle_and_divisible_witness :
    (SockBundle.trivial 3 ℕ).Trivializable ∧
      IsStronglyDivisible 3 (ℕ × Fin 3) ∧ IsWeaklyDivisible 3 (ℕ × Fin 3) := by
  have hStrong : IsStronglyDivisible 3 (ℕ × Fin 3) := ⟨ℕ, ⟨Equiv.refl _⟩⟩
  exact ⟨SockBundle.trivializable_trivial 3 ℕ, hStrong, hStrong.isWeaklyDivisible⟩

end Papers.arxiv_2309_11634

end
