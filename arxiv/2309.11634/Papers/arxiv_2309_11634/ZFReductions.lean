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

public import Papers.arxiv_2309_11634.ZFRecursion

/-!
# Internal `ZF` Reductions and `n = 1` Results for Sock Division

Internal set-theoretic proofs over `[M ⊨ zfTheory]` and syntactic provability theorems in
`Theory.Provable zfTheory` for §2–§3 of Patrick Lutz, *"Conway and Doyle Can Divide by Three,
But I Can't"* (`arXiv:2309.11634`, DOI `10.1007/s00283-023-10296-0`):

- Unconditional `n = 1` results (§2): `zf_sockDivision_one`, `provable_sockDivision_one`,
  `provable_countableChoiceForSize_one`, `provable_allSockBundlesTrivializable_one`,
  `provable_strongIffWeakDivisible_one`.
- Theorem 2 grid reduction: `zf_sockDivision_imp_countableChoiceForSize`,
  `provable_sockDivision_imp_countableChoice`.
- Theorem 3 forward direction: `zf_sockDivision_imp_mulEqRepeatedAdd`,
  `provable_sockDivision_imp_mulEqRepeatedAdd`.
- §3 sock geometry over linearly ordered base spaces: `zf_sockBundle_trivializable_of_linearOrder`,
  `provable_sockDivision_imp_linearOrder_trivializable`.
- §3 strong vs. weak divisibility: `zf_strongImpWeakDivisible`, `provable_strongImpWeakDivisible`,
  `zf_mulEqRepeatedAdd_imp_strongIffWeakDivisible`, `zf_sockDivision_imp_strongIffWeakDivisible`,
  `provable_sockDivision_imp_strongIffWeakDivisible`.

## Source correspondence

- `conway_dividing.tex`:
  - §2 line 109: `zf_sockDivision_one`, `provable_sockDivision_one`,
    `provable_countableChoiceForSize_one`, `provable_allSockBundlesTrivializable_one`,
    `provable_strongIffWeakDivisible_one`.
  - Theorem 2 (`thm-sock_division`, lines 116–153 & `socks_1`–`socks_6`):
    `zf_sockDivision_imp_countableChoiceForSize`, `provable_sockDivision_imp_countableChoice`.
  - Theorem 3 (`thm-sock_multiplication`, lines 210–216):
    `zf_sockDivision_imp_mulEqRepeatedAdd`, `provable_sockDivision_imp_mulEqRepeatedAdd`.
  - §3 Sock Geometry (line 254): `zf_sockBundle_trivializable_of_linearOrder`,
    `provable_sockDivision_imp_linearOrder_trivializable`.
  - §3 Divisibility (lines 262–268): `zf_strongImpWeakDivisible`,
    `provable_strongImpWeakDivisible`, `zf_mulEqRepeatedAdd_imp_strongIffWeakDivisible`,
    `zf_sockDivision_imp_strongIffWeakDivisible`,
    `provable_sockDivision_imp_strongIffWeakDivisible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

/-! ### 1. Substitution, Completeness, and Set-Builder Helpers -/

section Helpers

private lemma fin_snoc_empty {α : Type*} (x : α) : Fin.snoc (![] : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_cons {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (x : α) :
    Fin.snoc (Matrix.vecCons a v) x = Matrix.vecCons a (Fin.snoc v x) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc, Matrix.vecCons]
  · simp only [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1)
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <| congrArg _ (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst4 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

private lemma zf_provable_of_semantic {σ : Language.setTheory.Sentence}
    (h : ∀ (M : Type) [Language.setTheory.Structure M] [M ⊨ zfTheory], M ⊨ σ) :
    Theory.Provable zfTheory σ :=
  (Theory.provable_iff_models zfTheory σ).mpr (Theory.models_sentence_iff.mpr fun M ↦ h M)

private lemma zf_provable_imp {σ τ : Language.setTheory.Sentence}
    (h : ∀ (M : Type) [Language.setTheory.Structure M] [M ⊨ zfTheory], M ⊨ σ → M ⊨ τ) :
    Theory.Provable zfTheory (σ ⟹ τ) :=
  zf_provable_of_semantic fun M _ _ ↦ by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]; exact h M

private lemma hasPair_of_sep {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfTheory]
    {A B P F : M} (hP : ProdM A B P) {Φ : M → M → Prop}
    (hF : ∀ r : M, RelMem r F ↔ RelMem r P ∧
      ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b r ∧ Φ a b)
    (a b : M) : HasPairM F a b ↔ RelMem a A ∧ RelMem b B ∧ Φ a b := by
  have hP' := (prodM_iff A B P).mp hP; rw [hasPairM_iff]
  refine ⟨fun ⟨r, hr, hab⟩ ↦ ?_, fun ⟨ha, hb, hΦ⟩ ↦ ?_⟩
  · obtain ⟨a', ha', b', hb', hab', hΦ⟩ := ((hF r).mp hr).2
    obtain ⟨rfl, rfl⟩ := zf_pair_inj hab hab'; exact ⟨ha', hb', hΦ⟩
  · obtain ⟨r, hr⟩ := zf_pair a b
    exact ⟨r, (hF r).mpr ⟨relMem_of_hasPair (hP'.1 a ha b hb) hr, a, ha, b, hb, hr, hΦ⟩, hr⟩

private lemma relMem_sep_prod {M : Type*} [Language.setTheory.Structure M]
    {A B P F : M} {Φ : M → M → Prop}
    (hF : ∀ r : M, RelMem r F ↔ RelMem r P ∧
      ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b r ∧ Φ a b)
    {r : M} (hr : RelMem r F) :
    ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b r :=
  let ⟨a, ha, b, hb, hab, _⟩ := ((hF r).mp hr).2; ⟨a, ha, b, hb, hab⟩

private lemma relMem_sep_dom {M : Type*} [Language.setTheory.Structure M]
    {A B P F : M} {Φ : M → M → Prop}
    (hF : ∀ r : M, RelMem r F ↔ RelMem r P ∧
      ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b r ∧ Φ a b)
    {r : M} (hr : RelMem r F) : ∃ a : M, RelMem a A ∧ ∃ b : M, PairM a b r :=
  let ⟨a, ha, b, _, hab, _⟩ := ((hF r).mp hr).2; ⟨a, ha, b, hab⟩

private lemma zf_familyUnion_exists {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfTheory]
    {nM A X : M} (hX : SockBundleM nM A X) : ∃ U : M, FamilyUnionM A X U := by
  have hX' := (sockBundleM_iff nM A X).mp hX
  let φ : Language.setTheory.BoundedFormula Empty 4 := hasPairFormula.substBound ![&0, &2, &3]
  obtain ⟨R, hR⟩ := zf_repl (k := 1) φ ![X] A fun a ha ↦ by
    obtain ⟨x, hax⟩ := hX'.2.1 a ha
    refine ⟨x, ?_, fun y hy ↦ ?_⟩
    · simp only [φ, realize_subst3, fin_snoc_cons, fin_snoc_empty, realize_bvar_M,
        Matrix.cons_val_zero, ← hasPairM_iff_realize]; exact hax
    · simp only [φ, realize_subst3, fin_snoc_cons, fin_snoc_empty, realize_bvar_M,
        Matrix.cons_val_zero, ← hasPairM_iff_realize] at hy
      exact hX'.2.2.1 a ha y x hy hax
  obtain ⟨U, hU⟩ := zf_sUnion R; rw [sUnionM_iff] at hU
  refine ⟨U, (familyUnionM_iff A X U).mpr fun z ↦ (hU z).trans ?_⟩
  simp only [hR, φ, realize_subst3, fin_snoc_cons, fin_snoc_empty, realize_bvar_M,
    Matrix.cons_val_zero, ← hasPairM_iff_realize]
  exact ⟨fun ⟨x, ⟨a, ha, hax⟩, hzx⟩ ↦ ⟨a, ha, x, hax, hzx⟩,
    fun ⟨a, ha, x, hax, hzx⟩ ↦ ⟨x, ⟨a, ha, hax⟩, hzx⟩⟩

private lemma isFunction_of_funcOn {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfTheory]
    {A B f : M} (hf : FuncOnM A B f) : isFunctionFormula.Realize Empty.elim ![f] := by
  have hf' := (funcOnM_iff A B f).mp hf
  refine (realize_isFunctionFormula_iff f).mpr ⟨fun p hp ↦ ?_,
    fun p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ h1 h2 hx ↦ ?_⟩
  · obtain ⟨a, _, b, _, hab⟩ := hf'.1 p ((relMem_iff p f).mpr hp)
    exact ⟨a, b, (pairM_iff_realize a b p).mp hab⟩
  · obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := hf'.1 p₁ ((relMem_iff p₁ f).mpr hp₁)
    obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := hf'.1 p₂ ((relMem_iff p₂ f).mpr hp₂)
    obtain ⟨rfl, rfl⟩ := zf_pair_inj ((pairM_iff_realize x₁ y₁ p₁).mpr h1) hab₁
    obtain ⟨rfl, rfl⟩ := zf_pair_inj ((pairM_iff_realize x₂ y₂ p₂).mpr h2) hab₂
    exact hf'.2.2 x₁ ha₁ y₁ hb₁ y₂ hb₂
      ((hasPairM_iff f x₁ y₁).mpr ⟨p₁, (relMem_iff p₁ f).mpr hp₁, hab₁⟩)
      ((hasPairM_iff f x₁ y₂).mpr ⟨p₂, (relMem_iff p₂ f).mpr hp₂, hx ▸ hab₂⟩)

private lemma zf_trivializable_empty {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfTheory]
    {nM A X : M} (hn0 : EmptyM nM) (hX : SockBundleM nM A X) :
    TrivializableSockBundleM nM A X := by
  have hn0' := (emptyM_iff nM).mp hn0; have hX' := (sockBundleM_iff nM A X).mp hX
  obtain ⟨U, hU⟩ := zf_familyUnion_exists hX
  have hU_empty : EmptyM U := (emptyM_iff U).mpr fun z hz ↦ by
    obtain ⟨a, ha, x, hax, hzx⟩ := ((familyUnionM_iff A X U).mp hU z).mp hz
    obtain ⟨f, hf⟩ := (equinM_iff x nM).mp (hX'.2.2.2.2 a ha x hax)
    exact hn0' _ (((funcOnM_iff x nM f).mp ((bijectionM_iff x nM f).mp hf).1).2.1
      z hzx).choose_spec.1
  obtain ⟨P, hP⟩ := zf_prod A nM
  have hP_empty : EmptyM P := (emptyM_iff P).mpr fun z hz ↦ by
    obtain ⟨_, _, k, hk, _⟩ := ((prodM_iff A nM P).mp hP).2 z hz; exact hn0' k hk
  obtain ⟨e, he⟩ := zf_empty (M := M)
  have hUe : U = e := zf_empty_uniq hU_empty he; have hPe : P = e := zf_empty_uniq hP_empty he
  have hbij : BijectionM U P e := by
    rw [hUe, hPe, bijectionM_iff, funcOnM_iff]
    exact ⟨⟨fun p hp ↦ ((emptyM_iff e).mp he p hp).elim,
      fun a ha ↦ ((emptyM_iff e).mp he a ha).elim, fun a ha ↦ ((emptyM_iff e).mp he a ha).elim⟩,
      fun a₁ ha₁ ↦ ((emptyM_iff e).mp he a₁ ha₁).elim,
      fun b hb ↦ ((emptyM_iff e).mp he b hb).elim⟩
  refine (trivializableSockBundleM_iff nM A X).mpr ⟨U, P, e, hU, hP, hbij,
    fun a ha x z hzx hax ↦ ((emptyM_iff U).mp hU_empty z
      (((familyUnionM_iff A X U).mp hU z).mpr ⟨a, ha, x, hax, hzx⟩)).elim⟩

private lemma zf_trivialSockBundle_exists {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ zfTheory] (nM B P : M) (hP : ProdM B nM P) :
    ∃ X : M, SockBundleM nM B X ∧ FamilyUnionM B X P := by
  have hP' := (prodM_iff B nM P).mp hP
  obtain ⟨𝒫P, h𝒫P⟩ := zf_powerset P; rw [powersetM_iff] at h𝒫P; obtain ⟨Q, hQ⟩ := zf_prod B 𝒫P
  let φ : Language.setTheory.BoundedFormula Empty 6 :=
    bdExMem (&0) (bdExMem (&3) (isKuratowskiPairFormula.substBound ![&6, &7, &5] ⊓
      ∀' (memFormula (&8) (&7) ⇔ bdExMem (&1)
        (isKuratowskiPairFormula.substBound ![&6, &9, &8]))))
  obtain ⟨X, hX⟩ := zf_sep (k := 4) φ ![B, nM, P, 𝒫P] Q
  have hF (r : M) : RelMem r X ↔ RelMem r Q ∧ ∃ b : M, RelMem b B ∧ ∃ S : M, RelMem S 𝒫P ∧
      PairM b S r ∧ ∀ q : M, RelMem q S ↔ ∃ k : M, RelMem k nM ∧ PairM b k q := by
    refine (hX r).trans (and_congr_right fun _ ↦ ?_)
    simp only [φ, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, realize_memFormula, realize_subst3, fin_snoc_cons,
      fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← pairM_iff_realize, ← relMem_iff]
  have hhas (b S : M) := hasPair_of_sep hQ hF b S
  have hmem (b : M) (hb : RelMem b B) : ∃ S : M, HasPairM X b S := by
    obtain ⟨sb, hsb⟩ := zf_sing b; have hsb' := (singM_iff b sb).mp hsb
    obtain ⟨S, hS⟩ := zf_prod sb nM; have hS' := (prodM_iff sb nM S).mp hS
    have hSiff (q : M) : RelMem q S ↔ ∃ k : M, RelMem k nM ∧ PairM b k q :=
      ⟨fun hq ↦ let ⟨u, hu, k, hk, hqk⟩ := hS'.2 q hq; ⟨k, hk, (hsb' u).mp hu ▸ hqk⟩,
       fun ⟨k, hk, hqk⟩ ↦ relMem_of_hasPair (hS'.1 b ((hsb' b).mpr rfl) k hk) hqk⟩
    have hS𝒫 : RelMem S 𝒫P := (h𝒫P S).mpr fun q hq ↦ by
      obtain ⟨k, hk, hqk⟩ := (hSiff q).mp hq
      exact relMem_of_hasPair (hP'.1 b hb k hk) hqk
    exact ⟨S, (hhas b S).mpr ⟨hb, hS𝒫, hSiff⟩⟩
  have hequin (b : M) (_ : RelMem b B) (S : M) (hXS : HasPairM X b S) : EquinM S nM := by
    obtain ⟨_, _, hSiff⟩ := (hhas b S).mp hXS; obtain ⟨SP, hSP⟩ := zf_prod S nM
    let ψ : Language.setTheory.BoundedFormula Empty 5 :=
      bdExMem (&2) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&5, &6, &4] ⊓
        isKuratowskiPairFormula.substBound ![&0, &6, &5]))
    obtain ⟨g, hg⟩ := zf_sep (k := 3) ψ ![b, nM, S] SP
    have hG (r : M) : RelMem r g ↔ RelMem r SP ∧ ∃ q : M, RelMem q S ∧ ∃ k : M, RelMem k nM ∧
        PairM q k r ∧ PairM b k q := by
      refine (hg r).trans (and_congr_right fun _ ↦ ?_)
      simp only [ψ, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3, fin_snoc_cons,
        fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← pairM_iff_realize, ← relMem_iff]
    have hhasg (q k : M) := hasPair_of_sep hSP hG q k
    refine (equinM_iff S nM).mpr ⟨g, (bijectionM_iff S nM g).mpr ⟨(funcOnM_iff S nM g).mpr
      ⟨fun _ hr ↦ relMem_sep_prod hG hr,
       fun q hq ↦ let ⟨k, hk, hbk⟩ := (hSiff q).mp hq; ⟨k, hk, (hhasg q k).mpr ⟨hq, hk, hbk⟩⟩,
       fun q _ k₁ _ k₂ _ h1 h2 ↦ (zf_pair_inj ((hhasg q k₁).mp h1).2.2
         ((hhasg q k₂).mp h2).2.2).2⟩,
      fun q₁ _ q₂ _ k _ h1 h2 ↦ zf_pair_uniq ((hhasg q₁ k).mp h1).2.2 ((hhasg q₂ k).mp h2).2.2 ▸
        rfl,
      fun k hk ↦ let ⟨q, hq⟩ := zf_pair b k
        ⟨q, (hSiff q).mpr ⟨k, hk, hq⟩, (hhasg q k).mpr ⟨(hSiff q).mpr ⟨k, hk, hq⟩, hk, hq⟩⟩⟩⟩
  refine ⟨X, (sockBundleM_iff nM B X).mpr ⟨fun _ hr ↦ relMem_sep_dom hF hr, hmem,
    fun b _ S₁ S₂ h1 h2 ↦
      zf_ext fun q ↦ (((hhas b S₁).mp h1).2.2 q).trans (((hhas b S₂).mp h2).2.2 q).symm,
    fun b₁ _ b₂ _ hne S₁ S₂ h1 h2 q hq₁ hq₂ ↦ by
      obtain ⟨k₁, _, hbk₁⟩ := (((hhas b₁ S₁).mp h1).2.2 q).mp hq₁
      obtain ⟨k₂, _, hbk₂⟩ := (((hhas b₂ S₂).mp h2).2.2 q).mp hq₂
      exact hne (zf_pair_inj hbk₁ hbk₂).1, hequin⟩,
    (familyUnionM_iff B X P).mpr fun q ↦ ⟨fun hq ↦ by
      obtain ⟨b, hb, k, hk, hbk⟩ := hP'.2 q hq; obtain ⟨S, hXS⟩ := hmem b hb
      exact ⟨b, hb, S, hXS, (((hhas b S).mp hXS).2.2 q).mpr ⟨k, hk, hbk⟩⟩,
    fun ⟨b, hb, S, hXS, hqS⟩ ↦ by
      obtain ⟨k, hk, hbk⟩ := (((hhas b S).mp hXS).2.2 q).mp hqS
      exact relMem_of_hasPair (hP'.1 b hb k hk) hbk⟩⟩

end Helpers

/-! ### 2. Unconditional `n = 1` Sock Division and Trivializability (§2, line 109) -/

section OneCase
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

omit hM in
private lemma zf_equin_one_unique {x oneM : M} (h1 : NatM 1 oneM) (hx : EquinM x oneM) :
    ∃! z : M, RelMem z x := by
  obtain ⟨z0, hz0, hsucc⟩ := (natM_succ_iff 0 oneM).mp h1
  have hz0' := (emptyM_iff z0).mp ((natM_zero_iff z0).mp hz0)
  have hsucc' := (succM_iff z0 oneM).mp hsucc
  obtain ⟨f, hf⟩ := (equinM_iff x oneM).mp hx
  have hf' := (bijectionM_iff x oneM f).mp hf; have hfunc := (funcOnM_iff x oneM f).mp hf'.1
  obtain ⟨z, hzx, hfz⟩ := hf'.2.2 z0 ((hsucc' z0).mpr (.inr rfl))
  refine ⟨z, hzx, fun z' hz'x ↦ ?_⟩
  obtain ⟨k, hk, hfz'⟩ := hfunc.2.1 z' hz'x
  have hk0 : k = z0 := ((hsucc' k).mp hk).elim (fun h ↦ (hz0' k h).elim) id
  exact hf'.2.1 z' hz'x z hzx z0 ((hsucc' z0).mpr (.inr rfl)) (hk0 ▸ hfz') hfz

private lemma zf_sockBundle_one_proj_bij {oneM A X U : M} (h1 : NatM 1 oneM)
    (hX : SockBundleM oneM A X) (hU : FamilyUnionM A X U) :
    ∃ f : M, BijectionM U A f ∧
      ∀ a x z : M, RelMem a A → HasPairM X a x → RelMem z x → HasPairM f z a := by
  have hX' := (sockBundleM_iff oneM A X).mp hX; have hU' := (familyUnionM_iff A X U).mp hU
  obtain ⟨UA, hUA⟩ := zf_prod U A
  let φ : Language.setTheory.BoundedFormula Empty 5 :=
    bdExMem (&2) (bdExMem (&0) (isKuratowskiPairFormula.substBound ![&5, &6, &4] ⊓
      ∃' (hasPairFormula.substBound ![&1, &6, &7] ⊓ memFormula (&5) (&7))))
  obtain ⟨f, hf⟩ := zf_sep (k := 3) φ ![A, X, U] UA
  have hF (q : M) : RelMem q f ↔ RelMem q UA ∧ ∃ z : M, RelMem z U ∧ ∃ a : M, RelMem a A ∧
      PairM z a q ∧ ∃ x : M, HasPairM X a x ∧ RelMem z x := by
    refine (hf q).trans (and_congr_right fun _ ↦ ?_)
    simp only [φ, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      realize_memFormula, realize_subst3, fin_snoc_cons, fin_snoc_empty, realize_bvar_M,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize,
      ← hasPairM_iff_realize, ← relMem_iff]
  have hhas (z a : M) := hasPair_of_sep hUA hF z a
  refine ⟨f, (bijectionM_iff U A f).mpr ⟨(funcOnM_iff U A f).mpr
    ⟨fun _ hq ↦ relMem_sep_prod hF hq,
     fun z hz ↦ let ⟨a, ha, x, hax, hzx⟩ := (hU' z).mp hz
       ⟨a, ha, (hhas z a).mpr ⟨hz, ha, x, hax, hzx⟩⟩,
     fun z _ a₁ ha₁ a₂ ha₂ hf1 hf2 ↦ by
       obtain ⟨_, _, x₁, hax₁, hzx₁⟩ := (hhas z a₁).mp hf1
       obtain ⟨_, _, x₂, hax₂, hzx₂⟩ := (hhas z a₂).mp hf2
       by_contra hne
       exact hX'.2.2.2.1 a₁ ha₁ a₂ ha₂ hne x₁ x₂ hax₁ hax₂ z hzx₁ hzx₂⟩,
    fun z₁ _ z₂ _ a ha hf1 hf2 ↦ by
      obtain ⟨_, _, x₁, hax₁, hzx₁⟩ := (hhas z₁ a).mp hf1
      obtain ⟨_, _, x₂, hax₂, hzx₂⟩ := (hhas z₂ a).mp hf2
      obtain rfl := hX'.2.2.1 a ha x₁ x₂ hax₁ hax₂
      obtain ⟨w, _, hwu⟩ := zf_equin_one_unique h1 (hX'.2.2.2.2 a ha x₁ hax₁)
      exact (hwu z₁ hzx₁).trans (hwu z₂ hzx₂).symm,
    fun a ha ↦ by
      obtain ⟨x, hax⟩ := hX'.2.1 a ha
      obtain ⟨z, hzx, _⟩ := zf_equin_one_unique h1 (hX'.2.2.2.2 a ha x hax)
      have hzU : RelMem z U := (hU' z).mpr ⟨a, ha, x, hax, hzx⟩
      exact ⟨z, hzU, (hhas z a).mpr ⟨hzU, ha, x, hax, hzx⟩⟩⟩,
    fun a x z ha hax hzx ↦ (hhas z a).mpr ⟨(hU' z).mpr ⟨a, ha, x, hax, hzx⟩, ha, x, hax, hzx⟩⟩

/-- **Unconditional `n = 1` sock division (§2, line 109)**: inside any model of `zfTheory`, sock
division by `1` holds unconditionally because each size-`1` sock determines its unique base. -/
theorem zf_sockDivision_one {oneM : M} (h1 : NatM 1 oneM) :
    sockDivisionAtFormula.Realize Empty.elim ![oneM] := by
  refine (realize_sockDivisionAtFormula_iff oneM).mpr fun A B X Y UX UY hX hY hUX hUY hEq ↦ ?_
  obtain ⟨fX, hfX, _⟩ := zf_sockBundle_one_proj_bij h1 hX hUX
  obtain ⟨fY, hfY, _⟩ := zf_sockBundle_one_proj_bij h1 hY hUY
  exact zf_bij_trans (zf_bij_trans (zf_bij_symm ((equinM_iff UX A).mpr ⟨fX, hfX⟩)) hEq)
    ((equinM_iff UY B).mpr ⟨fY, hfY⟩)

/-- Every `1`-sock bundle in a model of `zfTheory` is trivializable (§2, line 109). -/
theorem zf_allSockBundlesTrivializable_one {oneM : M} (h1 : NatM 1 oneM) :
    allSockBundlesTrivializableAtFormula.Realize Empty.elim ![oneM] := by
  refine (realize_allSockBundlesTrivializableAtFormula_iff oneM).mpr fun A X hX ↦ ?_
  obtain ⟨z0, hz0, hsucc⟩ := (natM_succ_iff 0 oneM).mp h1
  have hz0' := (emptyM_iff z0).mp ((natM_zero_iff z0).mp hz0)
  have hsucc' := (succM_iff z0 oneM).mp hsucc; have hz0_mem : RelMem z0 oneM :=
    (hsucc' z0).mpr (.inr rfl)
  obtain ⟨U, hU⟩ := zf_familyUnion_exists hX; obtain ⟨π, hπ, hπ_mem⟩ :=
    zf_sockBundle_one_proj_bij h1 hX hU
  obtain ⟨P, hP⟩ := zf_prod A oneM; have hP' := (prodM_iff A oneM P).mp hP; obtain ⟨AP, hAP⟩ :=
    zf_prod A P
  let φ : Language.setTheory.BoundedFormula Empty 5 :=
    bdExMem (&0) (bdExMem (&2) (isKuratowskiPairFormula.substBound ![&5, &6, &4] ⊓
      isKuratowskiPairFormula.substBound ![&5, &1, &6]))
  obtain ⟨g, hg⟩ := zf_sep (k := 3) φ ![A, z0, P] AP
  have hG (q : M) : RelMem q g ↔ RelMem q AP ∧ ∃ a : M, RelMem a A ∧ ∃ p : M, RelMem p P ∧
      PairM a p q ∧ PairM a z0 p := by
    refine (hg q).trans (and_congr_right fun _ ↦ ?_)
    simp only [φ, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3, fin_snoc_cons,
      fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← pairM_iff_realize, ← relMem_iff]
  have hhasg (a p : M) := hasPair_of_sep hAP hG a p
  have hgBij : BijectionM A P g := (bijectionM_iff A P g).mpr ⟨(funcOnM_iff A P g).mpr
    ⟨fun _ hq ↦ relMem_sep_prod hG hq,
     fun a ha ↦ let ⟨p, hp⟩ := zf_pair a z0; let hpP := relMem_of_hasPair (hP'.1 a ha z0 hz0_mem) hp
       ⟨p, hpP, (hhasg a p).mpr ⟨ha, hpP, hp⟩⟩,
     fun a _ p₁ _ p₂ _ hf1 hf2 ↦ zf_pair_uniq ((hhasg a p₁).mp hf1).2.2 ((hhasg a p₂).mp hf2).2.2⟩,
    fun a₁ _ a₂ _ p _ hf1 hf2 ↦
      (zf_pair_inj ((hhasg a₁ p).mp hf1).2.2 ((hhasg a₂ p).mp hf2).2.2).1,
    fun p hp ↦ by
      obtain ⟨a, ha, k, hk, hakp⟩ := hP'.2 p hp
      have hkz : k = z0 := ((hsucc' k).mp hk).elim (fun h ↦ (hz0' k h).elim) id
      exact ⟨a, ha, (hhasg a p).mpr ⟨ha, hp, hkz ▸ hakp⟩⟩⟩
  obtain ⟨f, hf, hf_comp⟩ := zf_func_comp hπ hgBij
  refine (trivializableSockBundleM_iff oneM A X).mpr ⟨U, P, f, hU, hP, hf,
    fun a ha x z hzx hax ↦ ?_⟩
  obtain ⟨p, hp⟩ := zf_pair a z0
  have hpP : RelMem p P := relMem_of_hasPair (hP'.1 a ha z0 hz0_mem) hp
  have hzU : RelMem z U := ((familyUnionM_iff A X U).mp hU z).mpr ⟨a, ha, x, hax, hzx⟩
  exact ⟨z0, hz0_mem, p, hp, (hf_comp z p hzU hpP).mpr
    ⟨a, ha, hπ_mem a x z ha hax hzx, (hhasg a p).mpr ⟨ha, hpP, hp⟩⟩⟩

/-- **Syntactic unconditional `n = 1` sock division (§2, line 109)**: `zfTheory` proves
`sockDivisionSentence 1`. -/
theorem provable_sockDivision_one : Theory.Provable zfTheory (sockDivisionSentence 1) :=
  zf_provable_of_semantic fun M _ _ ↦ (realize_sockDivisionSentence_iff M 1).mpr
    fun _ h1 ↦ (realize_sockDivisionAtFormula_iff _).mp (zf_sockDivision_one h1)

/-- **Syntactic unconditional `n = 1` bundle trivializability (§2, line 109)**: `zfTheory` proves
`allSockBundlesTrivializableSentence 1`. -/
theorem provable_allSockBundlesTrivializable_one :
    Theory.Provable zfTheory (allSockBundlesTrivializableSentence 1) :=
  zf_provable_of_semantic fun M _ _ ↦ (realize_allSockBundlesTrivializableSentence_iff M 1).mpr
    fun _ h1 ↦ (realize_allSockBundlesTrivializableAtFormula_iff _).mp
      (zf_allSockBundlesTrivializable_one h1)

end OneCase

/-! ### 3. Theorem 3 Forward Direction (`sockDivision → mulEqRepeatedAdd`) -/

section RepeatedAddition
variable {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfTheory]

/-- **Theorem 3 forward direction (`thm-sock_multiplication`, lines 210–216)**: inside any model of
`zfTheory`, sock division by `nM` implies `|⋃_{a ∈ A} X_a| = |A × nM|` via row and column
partitions of `(⋃_{a ∈ A} X_a) × nM`. -/
theorem zf_sockDivision_imp_mulEqRepeatedAdd (nM : M) :
    sockDivisionAtFormula.Realize Empty.elim ![nM] →
      mulEqRepeatedAddAtFormula.Realize Empty.elim ![nM] := by
  intro hdiv
  have hdiv' := (realize_sockDivisionAtFormula_iff nM).mp hdiv
  refine (realize_mulEqRepeatedAddAtFormula_iff nM).mpr fun A X UX P hX hUX hP ↦ ?_
  have hX' := (sockBundleM_iff nM A X).mp hX; have hUX' := (familyUnionM_iff A X UX).mp hUX
  have hP' := (prodM_iff A nM P).mp hP
  obtain ⟨Grid, hGrid⟩ := zf_prod UX nM; have hGrid' := (prodM_iff UX nM Grid).mp hGrid
  obtain ⟨RowB, hRowB, hRowU⟩ := zf_trivialSockBundle_exists nM UX Grid hGrid
  obtain ⟨PGrid, hPGrid⟩ := zf_powerset Grid; rw [powersetM_iff] at hPGrid
  obtain ⟨CP, hCP⟩ := zf_prod P PGrid
  let φ : Language.setTheory.BoundedFormula Empty 7 :=
    bdExMem (&3) (bdExMem (&4) (isKuratowskiPairFormula.substBound ![&7, &8, &6] ⊓
      bdExMem (&0) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&9, &10, &7] ⊓
        ∃' (hasPairFormula.substBound ![&2, &9, &11] ⊓
          ∀' (memFormula (&12) (&8) ⇔
            bdExMem (&11) (isKuratowskiPairFormula.substBound ![&13, &10, &12])))))))
  obtain ⟨ColB, hColB⟩ := zf_sep (k := 5) φ ![A, nM, X, P, PGrid] CP
  have hF (r : M) : RelMem r ColB ↔ RelMem r CP ∧ ∃ p : M, RelMem p P ∧
      ∃ T : M, RelMem T PGrid ∧ PairM p T r ∧ ∃ a : M, RelMem a A ∧ ∃ k : M, RelMem k nM ∧
        PairM a k p ∧ ∃ x : M, HasPairM X a x ∧
          ∀ q : M, RelMem q T ↔ ∃ y : M, RelMem y x ∧ PairM y k q := by
    refine (hColB r).trans (and_congr_right fun _ ↦ ?_)
    simp only [φ, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_memFormula, realize_subst3,
      fin_snoc_cons, fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← pairM_iff_realize, ← hasPairM_iff_realize, ← relMem_iff]
  have hhas (p T : M) := hasPair_of_sep hCP hF p T
  have hmem (p : M) (hp : RelMem p P) : ∃ T : M, HasPairM ColB p T := by
    obtain ⟨a, ha, k, hk, hak⟩ := hP'.2 p hp; obtain ⟨x, hax⟩ := hX'.2.1 a ha
    obtain ⟨sk, hsk⟩ := zf_sing k; have hsk' := (singM_iff k sk).mp hsk
    obtain ⟨T, hT⟩ := zf_prod x sk; have hT' := (prodM_iff x sk T).mp hT
    have hTiff (q : M) : RelMem q T ↔ ∃ y : M, RelMem y x ∧ PairM y k q :=
      ⟨fun hq ↦ let ⟨y, hy, u, hu, hqu⟩ := hT'.2 q hq; ⟨y, hy, (hsk' u).mp hu ▸ hqu⟩,
       fun ⟨y, hy, hqk⟩ ↦ relMem_of_hasPair (hT'.1 y hy k ((hsk' k).mpr rfl)) hqk⟩
    have hT𝒫 : RelMem T PGrid := (hPGrid T).mpr fun q hq ↦ by
      obtain ⟨y, hy, hqk⟩ := (hTiff q).mp hq
      exact relMem_of_hasPair (hGrid'.1 y ((hUX' y).mpr ⟨a, ha, x, hax, hy⟩) k hk) hqk
    exact ⟨T, (hhas p T).mpr ⟨hp, hT𝒫, a, ha, k, hk, hak, x, hax, hTiff⟩⟩
  have hequin (p T : M) (hpT : HasPairM ColB p T) : EquinM T nM := by
    obtain ⟨_, _, a, ha, k, _, _, x, hax, hTiff⟩ := (hhas p T).mp hpT
    obtain ⟨TP, hTP⟩ := zf_prod T x
    let ψ : Language.setTheory.BoundedFormula Empty 5 :=
      bdExMem (&1) (bdExMem (&2) (isKuratowskiPairFormula.substBound ![&6, &0, &5] ⊓
        isKuratowskiPairFormula.substBound ![&5, &6, &4]))
    obtain ⟨π, hπ⟩ := zf_sep (k := 3) ψ ![k, T, x] TP
    have hG (r : M) : RelMem r π ↔ RelMem r TP ∧ ∃ q : M, RelMem q T ∧ ∃ y : M, RelMem y x ∧
        PairM q y r ∧ PairM y k q := by
      refine (hπ r).trans (and_congr_right fun _ ↦ ?_)
      simp only [ψ, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3, fin_snoc_cons,
        fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← pairM_iff_realize, ← relMem_iff]
      exact ⟨fun ⟨q, hq, y, hy, h1, h2⟩ ↦ ⟨q, hq, y, hy, h2, h1⟩,
        fun ⟨q, hq, y, hy, h2, h1⟩ ↦ ⟨q, hq, y, hy, h1, h2⟩⟩
    have hhasπ (q y : M) := hasPair_of_sep hTP hG q y
    have hTx : EquinM T x := (equinM_iff T x).mpr ⟨π, (bijectionM_iff T x π).mpr
      ⟨(funcOnM_iff T x π).mpr
        ⟨fun _ hr ↦ relMem_sep_prod hG hr,
         fun q hq ↦ let ⟨y, hy, hqk⟩ := (hTiff q).mp hq
           ⟨y, hy, (hhasπ q y).mpr ⟨hq, hy, hqk⟩⟩,
         fun q _ y₁ _ y₂ _ h1 h2 ↦ (zf_pair_inj ((hhasπ q y₁).mp h1).2.2
           ((hhasπ q y₂).mp h2).2.2).1⟩,
       fun q₁ _ q₂ _ y _ h1 h2 ↦ zf_pair_uniq ((hhasπ q₁ y).mp h1).2.2
         ((hhasπ q₂ y).mp h2).2.2 ▸ rfl,
       fun y hy ↦ let ⟨q, hq⟩ := zf_pair y k
         ⟨q, (hTiff q).mpr ⟨y, hy, hq⟩, (hhasπ q y).mpr ⟨(hTiff q).mpr ⟨y, hy, hq⟩, hy, hq⟩⟩⟩⟩
    exact zf_bij_trans hTx (hX'.2.2.2.2 a ha x hax)
  have hColS : SockBundleM nM P ColB := (sockBundleM_iff nM P ColB).mpr
    ⟨fun _ hr ↦ relMem_sep_dom hF hr, hmem, fun p _ T₁ T₂ h1 h2 ↦ by
       obtain ⟨_, _, a₁, ha₁, k₁, _, hp₁, x₁, hax₁, hiff₁⟩ := (hhas p T₁).mp h1
       obtain ⟨_, _, a₂, ha₂, k₂, _, hp₂, x₂, hax₂, hiff₂⟩ := (hhas p T₂).mp h2
       obtain ⟨rfl, rfl⟩ := zf_pair_inj hp₁ hp₂
       obtain rfl := hX'.2.2.1 a₁ ha₁ x₁ x₂ hax₁ hax₂
       exact zf_ext fun q ↦ (hiff₁ q).trans (hiff₂ q).symm,
     fun p₁ _ p₂ _ hne T₁ T₂ h1 h2 q hq₁ hq₂ ↦ by
       obtain ⟨_, _, a₁, ha₁, k₁, _, hp₁, x₁, hax₁, hiff₁⟩ := (hhas p₁ T₁).mp h1
       obtain ⟨_, _, a₂, ha₂, k₂, _, hp₂, x₂, hax₂, hiff₂⟩ := (hhas p₂ T₂).mp h2
       obtain ⟨y₁, hy₁, hq₁p⟩ := (hiff₁ q).mp hq₁; obtain ⟨y₂, hy₂, hq₂p⟩ := (hiff₂ q).mp hq₂
       obtain ⟨rfl, rfl⟩ := zf_pair_inj hq₁p hq₂p
       by_cases ha : a₁ = a₂
       · subst ha; exact hne (zf_pair_uniq hp₁ hp₂)
       · exact hX'.2.2.2.1 a₁ ha₁ a₂ ha₂ ha x₁ x₂ hax₁ hax₂ y₁ hy₁ hy₂,
     fun p _ T h ↦ hequin p T h⟩
  have hColU : FamilyUnionM P ColB Grid := (familyUnionM_iff P ColB Grid).mpr fun q ↦ by
    refine ⟨fun hq ↦ ?_, fun ⟨p, _, T, hCT, hqT⟩ ↦ ?_⟩
    · obtain ⟨y, hyU, k, hk, hqk⟩ := hGrid'.2 q hq
      obtain ⟨a, ha, x, hax, hyx⟩ := (hUX' y).mp hyU; obtain ⟨p, hp⟩ := zf_pair a k
      have hpP : RelMem p P := relMem_of_hasPair (hP'.1 a ha k hk) hp
      obtain ⟨T, hCT⟩ := hmem p hpP
      obtain ⟨_, _, a', ha', k', _, hp', x', hax', hiff⟩ := (hhas p T).mp hCT
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hp hp'; obtain rfl := hX'.2.2.1 a ha x x' hax hax'
      exact ⟨p, hpP, T, hCT, (hiff q).mpr ⟨y, hyx, hqk⟩⟩
    · obtain ⟨_, _, a, ha, k, hk, _, x, hax, hiff⟩ := (hhas p T).mp hCT
      obtain ⟨y, hy, hqk⟩ := (hiff q).mp hqT
      exact relMem_of_hasPair (hGrid'.1 y ((hUX' y).mpr ⟨a, ha, x, hax, hy⟩) k hk) hqk
  exact hdiv' UX P RowB ColB Grid Grid hRowB hColS hRowU hColU (zf_bij_refl Grid)

/-- **Syntactic Theorem 3 forward direction (`thm-sock_multiplication`)**: `zfTheory` proves
`sockDivisionSentence n ⟹ mulEqRepeatedAddSentence n` for every `n : ℕ`. -/
theorem provable_sockDivision_imp_mulEqRepeatedAdd (n : ℕ) :
    Theory.Provable zfTheory (sockDivisionSentence n ⟹ mulEqRepeatedAddSentence n) :=
  zf_provable_imp fun M _ _ hsock ↦ (realize_mulEqRepeatedAddSentence_iff M n).mpr fun nM hn ↦
    (realize_mulEqRepeatedAddAtFormula_iff nM).mp <| zf_sockDivision_imp_mulEqRepeatedAdd nM <|
      (realize_sockDivisionAtFormula_iff nM).mpr
        ((realize_sockDivisionSentence_iff M n).mp hsock nM hn)

end RepeatedAddition

/-! ### 4. Theorem 2 Grid Reduction (`sockDivision → countableChoiceForSize`) -/

section GridReduction
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

private def LexLtM (p₁ p₂ : M) : Prop :=
  ∃ m₁ k₁ m₂ k₂ : M, PairM m₁ k₁ p₁ ∧ PairM m₂ k₂ p₂ ∧
    (RelMem m₁ m₂ ∨ (m₁ = m₂ ∧ RelMem k₁ k₂))

private def lexLtFormula : Language.setTheory.BoundedFormula Empty 2 :=
  ∃' ∃' ∃' ∃'
    (isKuratowskiPairFormula.substBound ![&2, &4, &0] ⊓
     isKuratowskiPairFormula.substBound ![&3, &5, &1] ⊓
     (memFormula (&2) (&3) ⊔ ((&2 =' &3) ⊓ memFormula (&4) (&5))))

omit hM in
private lemma realize_lexLtFormula_iff (p₁ p₂ : M) :
    lexLtFormula.Realize Empty.elim ![p₁, p₂] ↔ LexLtM p₁ p₂ := by
  simp only [lexLtFormula, LexLtM, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_memFormula,
    realize_subst3, fin_snoc_cons, fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize, ← relMem_iff]
  exact ⟨fun ⟨m₁, m₂, k₁, k₂, h⟩ ↦ ⟨m₁, k₁, m₂, k₂, h.1.1, h.1.2, h.2⟩,
    fun ⟨m₁, k₁, m₂, k₂, h1, h2, h3⟩ ↦ ⟨m₁, m₂, k₁, k₂, ⟨h1, h2⟩, h3⟩⟩

private lemma lexLt_asym {p₁ p₂ : M} (h₁ : LexLtM p₁ p₂) : ¬ LexLtM p₂ p₁ := by
  intro h₂
  obtain ⟨m₁, k₁, m₂, k₂, hp₁, hp₂, hord₁⟩ := h₁
  obtain ⟨m₂', k₂', m₁', k₁', hp₂', hp₁', hord₂⟩ := h₂
  obtain ⟨rfl, rfl⟩ := zf_pair_inj hp₁ hp₁'; obtain ⟨rfl, rfl⟩ := zf_pair_inj hp₂ hp₂'
  rcases hord₁ with hm | ⟨rfl, hk⟩ <;> rcases hord₂ with hm' | ⟨hm', hk'⟩
  · exact zf_mem_asym hm hm'
  · exact zf_mem_irrefl m₁ (hm' ▸ hm)
  · exact zf_mem_irrefl m₁ hm'
  · exact zf_mem_asym hk hk'

/-- **Theorem 2 grid reduction (`thm-sock_division`, lines 116–153 & figures `socks_1`–`socks_6`)**:
inside any model of `zfTheory`, for any nonzero finite ordinal `nM`, sock division by `nM`
implies countable choice for disjoint families of sets of size `nM`. -/
theorem zf_sockDivision_imp_countableChoiceForSize {nM : M} (hn : IsFiniteOrdinalM nM)
    (hne : ¬ EmptyM nM) :
    sockDivisionAtFormula.Realize Empty.elim ![nM] →
      countableChoiceForSizeAtFormula.Realize Empty.elim ![nM] := by
  intro hdiv
  refine (realize_countableChoiceForSizeAtFormula_iff nM).mpr fun ω X hω hX ↦ ?_
  have hω' := (omegaM_iff ω).mp hω; have hX' := (sockBundleM_iff nM ω X).mp hX
  obtain ⟨U, hU⟩ := zf_familyUnion_exists hX; have hU' := (familyUnionM_iff ω X U).mp hU
  obtain ⟨P, hP⟩ := zf_prod ω nM; have hP' := (prodM_iff ω nM P).mp hP
  obtain ⟨f, hf⟩ := (equinM_iff U P).mp
    ((realize_mulEqRepeatedAddAtFormula_iff nM).mp
      (zf_sockDivision_imp_mulEqRepeatedAdd nM hdiv) ω X U P hX hU hP)
  have hf' := (bijectionM_iff U P f).mp hf; have hff := (funcOnM_iff U P f).mp hf'.1
  obtain ⟨UP, hUP⟩ := zf_prod ω U
  let φ : Language.setTheory.BoundedFormula Empty 7 :=
    bdExMem (&0) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&7, &8, &6] ⊓
      ∃' (hasPairFormula.substBound ![&2, &7, &9] ⊓ memFormula (&8) (&9) ⊓
        bdExMem (&3) (hasPairFormula.substBound ![&4, &8, &10] ⊓
          bdAllMem (&9) (bdAllMem (&3) (hasPairFormula.substBound ![&4, &11, &12] ⟹
            ((&11 =' &8) ⊔ lexLtFormula.substBound ![&10, &12])))))))
  obtain ⟨c, hc⟩ := zf_sep (k := 5) φ ![ω, U, X, P, f] UP
  have hF (r : M) : RelMem r c ↔ RelMem r UP ∧ ∃ i : M, RelMem i ω ∧ ∃ y : M, RelMem y U ∧
      PairM i y r ∧ ∃ x : M, HasPairM X i x ∧ RelMem y x ∧ ∃ p : M, RelMem p P ∧ HasPairM f y p ∧
        ∀ y' : M, RelMem y' x → ∀ p' : M, RelMem p' P → HasPairM f y' p' →
          y' = y ∨ LexLtM p p' := by
    refine (hc r).trans (and_congr_right fun _ ↦ ?_)
    simp only [φ, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      realize_bdAllMem, realize_memFormula, realize_subst2, realize_subst3, fin_snoc_cons,
      fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← pairM_iff_realize, ← hasPairM_iff_realize, realize_lexLtFormula_iff, ← relMem_iff,
      and_assoc]
  have hhasc (i y : M) := hasPair_of_sep hUP hF i y
  have htot (i : M) (hi : RelMem i ω) :
      ∃ y : M, RelMem y U ∧ HasPairM c i y ∧ ∀ x : M, HasPairM X i x → RelMem y x := by
    obtain ⟨x, hax⟩ := hX'.2.1 i hi
    obtain ⟨g, hg⟩ := (equinM_iff x nM).mp (hX'.2.2.2.2 i hi x hax)
    have hg' := (bijectionM_iff x nM g).mp hg
    have hne_x : ∃ w : M, RelMem w x := by
      by_contra hem; apply hne; refine (emptyM_iff nM).mpr fun k hk ↦ ?_
      obtain ⟨w, hw, _⟩ := hg'.2.2 k hk; exact hem ⟨w, hw⟩
    let ψ₁ : Language.setTheory.BoundedFormula Empty 6 :=
      bdExMem (&0) (bdExMem (&1) (bdExMem (&3)
        (isKuratowskiPairFormula.substBound ![&5, &7, &8] ⊓
          hasPairFormula.substBound ![&2, &6, &8])))
    obtain ⟨M₁, hM₁⟩ := zf_sep (k := 4) ψ₁ ![x, nM, f, P] ω
    have hM₁_iff (m : M) : RelMem m M₁ ↔ RelMem m ω ∧
        ∃ w : M, RelMem w x ∧ ∃ k : M, RelMem k nM ∧ ∃ p : M, RelMem p P ∧
          PairM m k p ∧ HasPairM f w p := by
      refine (hM₁ m).trans (and_congr_right fun _ ↦ ?_)
      simp only [ψ₁, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3, fin_snoc_cons,
        fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← pairM_iff_realize, ← hasPairM_iff_realize, ← relMem_iff]
    have hM₁_ne : ∃ m : M, RelMem m M₁ := by
      obtain ⟨w, hwx⟩ := hne_x; obtain ⟨p, hp, hfp⟩ := hff.2.1 w ((hU' w).mpr ⟨i, hi, x, hax, hwx⟩)
      obtain ⟨m, hm, k, hk, hmkp⟩ := hP'.2 p hp
      exact ⟨m, (hM₁_iff m).mpr ⟨hm, w, hwx, k, hk, p, hp, hmkp, hfp⟩⟩
    obtain ⟨m₀, hm₀M₁, hm₀_min⟩ := zf_foundation hM₁_ne
    have hm₀ω : RelMem m₀ ω := ((hM₁_iff m₀).mp hm₀M₁).1
    let ψ₂ : Language.setTheory.BoundedFormula Empty 6 :=
      bdExMem (&0) (bdExMem (&2) (isKuratowskiPairFormula.substBound ![&3, &5, &7] ⊓
        hasPairFormula.substBound ![&1, &6, &7]))
    obtain ⟨K₀, hK₀⟩ := zf_sep (k := 4) ψ₂ ![x, f, P, m₀] nM
    have hK₀_iff (k : M) : RelMem k K₀ ↔ RelMem k nM ∧
        ∃ w : M, RelMem w x ∧ ∃ p : M, RelMem p P ∧ PairM m₀ k p ∧ HasPairM f w p := by
      refine (hK₀ k).trans (and_congr_right fun _ ↦ ?_)
      simp only [ψ₂, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3, fin_snoc_cons,
        fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← pairM_iff_realize, ← hasPairM_iff_realize, ← relMem_iff]
    have hK₀_ne : ∃ k : M, RelMem k K₀ := by
      obtain ⟨_, w, hwx, k, hk, p, hp, hmkp, hfp⟩ := (hM₁_iff m₀).mp hm₀M₁
      exact ⟨k, (hK₀_iff k).mpr ⟨hk, w, hwx, p, hp, hmkp, hfp⟩⟩
    obtain ⟨k₀, hk₀K₀, hk₀_min⟩ := zf_foundation hK₀_ne
    obtain ⟨hk₀n, y, hyx, p₀, hp₀P, hmk₀p₀, hfy⟩ := (hK₀_iff k₀).mp hk₀K₀
    have hyU : RelMem y U := (hU' y).mpr ⟨i, hi, x, hax, hyx⟩
    have hmin_y : ∀ y' : M, RelMem y' x → ∀ p' : M, RelMem p' P → HasPairM f y' p' →
        y' = y ∨ LexLtM p₀ p' := by
      intro y' hy'x p' hp'P hfy'
      obtain ⟨m', hm'ω, k', hk'n, hm'k'p'⟩ := hP'.2 p' hp'P
      have hm'M₁ : RelMem m' M₁ := (hM₁_iff m').mpr ⟨hm'ω, y', hy'x, k', hk'n, p', hp'P,
        hm'k'p', hfy'⟩
      rcases zf_omega_trichotomy ((hω' m₀).mp hm₀ω) ((hω' m').mp hm'ω) with hm0lt | rfl | hm0gt
      · exact .inr ⟨m₀, k₀, m', k', hmk₀p₀, hm'k'p', .inl hm0lt⟩
      · have hk'K₀ : RelMem k' K₀ := (hK₀_iff k').mpr ⟨hk'n, y', hy'x, p', hp'P, hm'k'p', hfy'⟩
        rcases zf_omega_trichotomy (isFiniteOrdinal_mem hn hk₀n) (isFiniteOrdinal_mem hn hk'n)
            with hk0lt | rfl | hk0gt
        · exact .inr ⟨m₀, k₀, m₀, k', hmk₀p₀, hm'k'p', .inr ⟨rfl, hk0lt⟩⟩
        · exact .inl (hf'.2.1 y' ((hU' y').mpr ⟨i, hi, x, hax, hy'x⟩) y hyU p₀ hp₀P
            ((zf_pair_uniq hm'k'p' hmk₀p₀) ▸ hfy') hfy)
        · exact (hk₀_min k' hk0gt hk'K₀).elim
      · exact (hm₀_min m' hm0gt hm'M₁).elim
    refine ⟨y, hyU, (hhasc i y).mpr ⟨hi, hyU, x, hax, hyx, p₀, hp₀P, hfy, hmin_y⟩,
      fun x' hax' ↦ (hX'.2.2.1 i hi x x' hax hax') ▸ hyx⟩
  have hcFunc : FuncOnM ω U c := (funcOnM_iff ω U c).mpr
    ⟨fun _ hr ↦ relMem_sep_prod hF hr,
     fun i hi ↦ let ⟨y, hy, hiy, _⟩ := htot i hi; ⟨y, hy, hiy⟩,
     fun i hi y₁ _ y₂ _ h1 h2 ↦ by
       obtain ⟨_, _, x₁, hax₁, hy₁x, p₁, hp₁P, hfy₁, hmin₁⟩ := (hhasc i y₁).mp h1
       obtain ⟨_, _, x₂, hax₂, hy₂x, p₂, hp₂P, hfy₂, hmin₂⟩ := (hhasc i y₂).mp h2
       obtain rfl := hX'.2.2.1 i hi x₁ x₂ hax₁ hax₂
       rcases hmin₁ y₂ hy₂x p₂ hp₂P hfy₂ with hEq | hlt₁₂
       · exact hEq.symm
       · rcases hmin₂ y₁ hy₁x p₁ hp₁P hfy₁ with hEq | hlt₂₁
         · exact hEq
         · exact (lexLt_asym hlt₁₂ hlt₂₁).elim⟩
  refine ⟨c, isFunction_of_funcOn hcFunc, fun i hi ↦
    let ⟨y, _, hcy, hyx⟩ := htot i hi; ⟨y, hcy, hyx⟩⟩

/-- **Syntactic Theorem 2 grid reduction (`thm-sock_division`)**: for every `n ≥ 1`, `zfTheory`
proves `sockDivisionSentence n ⟹ countableChoiceForSizeSentence n`. -/
theorem provable_sockDivision_imp_countableChoice {n : ℕ} (hn : 1 ≤ n) :
    Theory.Provable zfTheory (sockDivisionSentence n ⟹ countableChoiceForSizeSentence n) :=
  zf_provable_imp fun M _ _ hsock ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine (realize_countableChoiceForSizeSentence_iff M _).mpr fun nM hnM ↦ ?_
    obtain ⟨y, _, hy⟩ := (natM_succ_iff m nM).mp hnM
    have hne : ¬ EmptyM nM :=
      fun he ↦ (emptyM_iff nM).mp he y (((succM_iff y nM).mp hy y).mpr (.inr rfl))
    exact (realize_countableChoiceForSizeAtFormula_iff nM).mp <|
      zf_sockDivision_imp_countableChoiceForSize (isFiniteOrdinal_of_nat hnM) hne <|
        (realize_sockDivisionAtFormula_iff nM).mpr
          ((realize_sockDivisionSentence_iff M _).mp hsock nM hnM)

/-- **Syntactic unconditional `n = 1` countable choice (§2, line 109)**: `zfTheory` proves
`countableChoiceForSizeSentence 1`. -/
theorem provable_countableChoiceForSize_one :
    Theory.Provable zfTheory (countableChoiceForSizeSentence 1) :=
  .mp (provable_sockDivision_imp_countableChoice (le_refl 1)) provable_sockDivision_one

end GridReduction

/-! ### 5. Sock Geometry over Linearly Ordered Base Spaces (§3, line 254) -/

section LinearOrderTrivialization
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

private def StrictLinOrdM (x r : M) : Prop :=
  (∀ a : M, RelMem a x → ¬ HasPairM r a a) ∧
  (∀ a : M, RelMem a x → ∀ b : M, RelMem b x → ∀ c : M, RelMem c x →
    HasPairM r a b → HasPairM r b c → HasPairM r a c) ∧
  (∀ a : M, RelMem a x → ∀ b : M, RelMem b x → HasPairM r a b ∨ a = b ∨ HasPairM r b a)

omit hM in
private lemma strictLinOrd_asym {x r a b : M} (hr : StrictLinOrdM x r) (ha : RelMem a x)
    (hb : RelMem b x) (hab : HasPairM r a b) : ¬ HasPairM r b a :=
  fun hba ↦ hr.1 a ha (hr.2.1 a ha b hb a ha hab hba)

omit hM in
private lemma strictLinOrd_subset {x y r : M} (hr : StrictLinOrdM x r)
    (hsub : ∀ z : M, RelMem z y → RelMem z x) : StrictLinOrdM y r :=
  ⟨fun a ha ↦ hr.1 a (hsub a ha),
   fun a ha b hb c hc ↦ hr.2.1 a (hsub a ha) b (hsub b hb) c (hsub c hc),
   fun a ha b hb ↦ hr.2.2 a (hsub a ha) b (hsub b hb)⟩

private def OrdIsoM (m x r h : M) : Prop :=
  BijectionM m x h ∧
  ∀ i : M, RelMem i m → ∀ j : M, RelMem j m → ∀ u : M, RelMem u x → ∀ v : M, RelMem v x →
    HasPairM h i u → HasPairM h j v → RelMem i j → HasPairM r u v

private def ordIsoFormula : Language.setTheory.BoundedFormula Empty 4 :=
  isBijectionFormula.substBound ![&0, &1, &3] ⊓
    bdAllMem (&0) (bdAllMem (&0) (bdAllMem (&1) (bdAllMem (&1)
      ((hasPairFormula.substBound ![&3, &4, &6] ⊓ hasPairFormula.substBound ![&3, &5, &7]) ⟹
        (memFormula (&4) (&5) ⟹ hasPairFormula.substBound ![&2, &6, &7])))))

omit hM in
private lemma realize_ordIsoFormula_iff (m x r h : M) :
    ordIsoFormula.Realize Empty.elim ![m, x, r, h] ↔ OrdIsoM m x r h := by
  simp only [ordIsoFormula, OrdIsoM, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    realize_bdAllMem, realize_memFormula, realize_subst3, fin_snoc_cons, fin_snoc_empty,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    realize_isBijectionFormula_iff, ← hasPairM_iff_realize, ← relMem_iff, and_imp]

private lemma zf_finite_bij_remove {S b z₀ a g : M} (ha : ¬ RelMem a a)
    (hb : SuccM a b) (hz₀ : RelMem z₀ S) (hg : BijectionM S b g) (hgza : HasPairM g z₀ a) :
    ∃ S' : M, (∀ w : M, RelMem w S' ↔ RelMem w S ∧ w ≠ z₀) ∧ EquinM S' a := by
  have hb' := (succM_iff a b).mp hb; have hg' := (bijectionM_iff S b g).mp hg
  have hgfunc := (funcOnM_iff S b g).mp hg'.1
  obtain ⟨sz₀, hsz₀⟩ := zf_sing z₀; have hsz₀' := (singM_iff z₀ sz₀).mp hsz₀
  obtain ⟨S', hS'⟩ := zf_sdiff S sz₀
  have hS'_iff (w : M) : RelMem w S' ↔ RelMem w S ∧ w ≠ z₀ :=
    (hS' w).trans (and_congr_right fun _ ↦ not_congr (hsz₀' w))
  obtain ⟨P', hP'⟩ := zf_prod S' a
  let ψ : Language.setTheory.BoundedFormula Empty 5 :=
    bdExMem (&0) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&5, &6, &4] ⊓
      hasPairFormula.substBound ![&2, &5, &6]))
  obtain ⟨g', hg'f⟩ := zf_sep (k := 3) ψ ![S', a, g] P'
  have hG (q : M) : RelMem q g' ↔ RelMem q P' ∧ ∃ w : M, RelMem w S' ∧ ∃ k : M, RelMem k a ∧
      PairM w k q ∧ HasPairM g w k := by
    refine (hg'f q).trans (and_congr_right fun _ ↦ ?_)
    simp only [ψ, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3, fin_snoc_cons,
      fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← pairM_iff_realize, ← hasPairM_iff_realize, ← relMem_iff]
  have hhas (w k : M) := hasPair_of_sep hP' hG w k
  refine ⟨S', hS'_iff, (equinM_iff S' a).mpr ⟨g', (bijectionM_iff S' a g').mpr
    ⟨(funcOnM_iff S' a g').mpr
      ⟨fun _ hq ↦ relMem_sep_prod hG hq,
       fun w hw ↦ by
         obtain ⟨hwS, hwne⟩ := (hS'_iff w).mp hw; obtain ⟨k, hkb, hwk⟩ := hgfunc.2.1 w hwS
         rcases (hb' k).mp hkb with hka | rfl
         · exact ⟨k, hka, (hhas w k).mpr ⟨hw, hka, hwk⟩⟩
         · exact (hwne (hg'.2.1 w hwS z₀ hz₀ k hkb hwk hgza)).elim,
       fun w hw k₁ hk₁ k₂ hk₂ h1 h2 ↦ hgfunc.2.2 w ((hS'_iff w).mp hw).1 k₁
         ((hb' k₁).mpr (.inl hk₁)) k₂ ((hb' k₂).mpr (.inl hk₂))
         ((hhas w k₁).mp h1).2.2 ((hhas w k₂).mp h2).2.2⟩,
     fun w₁ hw₁ w₂ hw₂ k hk h1 h2 ↦ hg'.2.1 w₁ ((hS'_iff w₁).mp hw₁).1 w₂
       ((hS'_iff w₂).mp hw₂).1 k ((hb' k).mpr (.inl hk)) ((hhas w₁ k).mp h1).2.2
       ((hhas w₂ k).mp h2).2.2,
     fun k hk ↦ by
       obtain ⟨w, hwS, hwk⟩ := hg'.2.2 k ((hb' k).mpr (.inl hk))
       have hwne : w ≠ z₀ := by
         rintro rfl
         exact ha (hgfunc.2.2 w hz₀ k ((hb' k).mpr (.inl hk)) a ((hb' a).mpr (.inr rfl))
           hwk hgza ▸ hk)
       have hwS' : RelMem w S' := (hS'_iff w).mpr ⟨hwS, hwne⟩
       exact ⟨w, hwS', (hhas w k).mpr ⟨hwS', hk, hwk⟩⟩⟩⟩⟩

private lemma zf_finite_strictLinOrd_max {m y r : M} (hm : IsFiniteOrdinalM m) (hym : EquinM y m)
    (hr : StrictLinOrdM y r) (hne : ∃ w : M, RelMem w y) :
    ∃ z : M, RelMem z y ∧ ∀ w : M, RelMem w y → w = z ∨ HasPairM r w z := by
  obtain ⟨Py, hPy⟩ := zf_powerset y; rw [powersetM_iff] at hPy
  let χ : Language.setTheory.BoundedFormula Empty 4 :=
    (∼(isEmptyFormula.substBound ![&3])) ⟹
      bdAllMem (&2) (equinFormula.substBound ![&4, &3] ⟹
        bdExMem (&4) (bdAllMem (&4) ((&6 =' &5) ⊔ hasPairFormula.substBound ![&1, &6, &5])))
  have hχ (k : M) : χ.Realize Empty.elim (Fin.snoc ![y, r, Py] k) ↔
      ¬ EmptyM k → ∀ S : M, RelMem S Py → EquinM S k →
        ∃ z : M, RelMem z S ∧ ∀ w : M, RelMem w S → w = z ∨ HasPairM r w z := by
    simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bdAllMem,
      realize_bdExMem, realize_subst1, realize_subst2, realize_subst3, fin_snoc_cons,
      fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      realize_isEmptyFormula_iff, realize_equinFormula_iff, ← hasPairM_iff_realize, ← relMem_iff,
      ← emptyM_iff]
  have hmax : ∀ k : M, IsFiniteOrdinalM k → ¬ EmptyM k → ∀ S : M, RelMem S Py → EquinM S k →
        ∃ z : M, RelMem z S ∧ ∀ w : M, RelMem w S → w = z ∨ HasPairM r w z := by
    intro k hk
    refine (hχ k).mp (zf_omega_induction χ ![y, r, Py]
      (fun e he ↦ (hχ e).mpr fun hne' ↦ (hne' he).elim)
      (fun a b ha hab ih ↦ (hχ b).mpr fun _ S hSPy hSb ↦ ?_) k hk)
    have hab' := (succM_iff a b).mp hab
    obtain ⟨g, hg⟩ := (equinM_iff S b).mp hSb; have hg' := (bijectionM_iff S b g).mp hg
    obtain ⟨z₀, hz₀S, hgza⟩ := hg'.2.2 a ((hab' a).mpr (.inr rfl))
    obtain ⟨S', hS'_iff, hS'a⟩ := zf_finite_bij_remove (zf_mem_irrefl a) hab hz₀S hg hgza
    by_cases haE : EmptyM a
    · refine ⟨z₀, hz₀S, fun w hwS ↦ .inl ?_⟩; by_contra hne'
      obtain ⟨g', hg'⟩ := (equinM_iff S' a).mp hS'a
      obtain ⟨k', hk', _⟩ := ((funcOnM_iff S' a g').mp ((bijectionM_iff S' a g').mp hg').1).2.1
        w ((hS'_iff w).mpr ⟨hwS, hne'⟩)
      exact (emptyM_iff a).mp haE k' hk'
    · have hS'Py : RelMem S' Py := (hPy S').mpr fun w hw ↦ (hPy S).mp hSPy w ((hS'_iff w).mp hw).1
      obtain ⟨z₁, hz₁S', hz₁max⟩ := (hχ a).mp ih haE S' hS'Py hS'a
      have hz₁S : RelMem z₁ S := ((hS'_iff z₁).mp hz₁S').1
      rcases hr.2.2 z₁ ((hPy S).mp hSPy z₁ hz₁S) z₀ ((hPy S).mp hSPy z₀ hz₀S) with
          h10 | h1eq0 | h01
      · refine ⟨z₀, hz₀S, fun w hwS ↦ ?_⟩
        by_cases hwz : w = z₀
        · exact .inl hwz
        · rcases hz₁max w ((hS'_iff w).mpr ⟨hwS, hwz⟩) with rfl | hw1
          · exact .inr h10
          · exact .inr (hr.2.1 w ((hPy S).mp hSPy w hwS) z₁ ((hPy S).mp hSPy z₁ hz₁S)
              z₀ ((hPy S).mp hSPy z₀ hz₀S) hw1 h10)
      · exact ⟨z₁, hz₁S, fun w hwS ↦ by
          by_cases hwz : w = z₀
          · exact .inl (hwz.trans h1eq0.symm)
          · exact hz₁max w ((hS'_iff w).mpr ⟨hwS, hwz⟩)⟩
      · refine ⟨z₁, hz₁S, fun w hwS ↦ ?_⟩
        by_cases hwz : w = z₀
        · exact .inr (hwz ▸ h01)
        · exact hz₁max w ((hS'_iff w).mpr ⟨hwS, hwz⟩)
  exact hmax m hm (fun he ↦ let ⟨w, hw⟩ := hne; let ⟨g, hg⟩ := (equinM_iff y m).mp hym
    let ⟨k, hk, _⟩ := ((funcOnM_iff y m g).mp ((bijectionM_iff y m g).mp hg).1).2.1 w hw
    (emptyM_iff m).mp he k hk) y ((hPy y).mpr fun _ h ↦ h) hym

private lemma zf_finite_bij_remove_any {y b z₀ a g : M} (ha : ¬ RelMem a a)
    (hb : SuccM a b) (hz₀ : RelMem z₀ y) (hg : BijectionM y b g) :
    ∃ y' : M, (∀ w : M, RelMem w y' ↔ RelMem w y ∧ w ≠ z₀) ∧ EquinM y' a := by
  have hb' := (succM_iff a b).mp hb; have hg' := (bijectionM_iff y b g).mp hg
  have hgf := (funcOnM_iff y b g).mp hg'.1
  obtain ⟨w₀, hw₀y, hgw₀a⟩ := hg'.2.2 a ((hb' a).mpr (.inr rfl))
  obtain ⟨c₀, hc₀b, hgz₀c₀⟩ := hgf.2.1 z₀ hz₀
  by_cases hc₀a : c₀ = a
  · have hwz : w₀ = z₀ := hg'.2.1 w₀ hw₀y z₀ hz₀ a ((hb' a).mpr (.inr rfl)) hgw₀a (hc₀a ▸ hgz₀c₀)
    exact zf_finite_bij_remove ha hb hz₀ hg (hwz ▸ hgw₀a)
  · have hc₀a_mem : RelMem c₀ a := ((hb' c₀).mp hc₀b).resolve_right hc₀a
    have hwne : w₀ ≠ z₀ := fun hEq ↦ hc₀a (hgf.2.2 z₀ hz₀ c₀ hc₀b a ((hb' a).mpr (.inr rfl))
      hgz₀c₀ (hEq ▸ hgw₀a))
    obtain ⟨sz₀, hsz₀⟩ := zf_sing z₀; have hsz₀' := (singM_iff z₀ sz₀).mp hsz₀
    obtain ⟨y', hy'⟩ := zf_sdiff y sz₀
    have hy'_iff (w : M) : RelMem w y' ↔ RelMem w y ∧ w ≠ z₀ :=
      (hy' w).trans (and_congr_right fun _ ↦ not_congr (hsz₀' w))
    have hw₀y' : RelMem w₀ y' := (hy'_iff w₀).mpr ⟨hw₀y, hwne⟩
    obtain ⟨Py'a, hPy'a⟩ := zf_prod y' a
    let τ : Language.setTheory.BoundedFormula Empty 7 :=
      bdExMem (&0) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&7, &8, &6] ⊓
        (((&7 =' &2) ⊓ (&8 =' &3)) ⊔
         (∼(&7 =' &2) ⊓ hasPairFormula.substBound ![&4, &7, &8]))))
    obtain ⟨g', hg'f⟩ := zf_sep (k := 5) τ ![y', a, w₀, c₀, g] Py'a
    have hG (q : M) : RelMem q g' ↔ RelMem q Py'a ∧ ∃ w : M, RelMem w y' ∧ ∃ k : M, RelMem k a ∧
        PairM w k q ∧ ((w = w₀ ∧ k = c₀) ∨ (w ≠ w₀ ∧ HasPairM g w k)) := by
      refine (hg'f q).trans (and_congr_right fun _ ↦ ?_)
      simp only [τ, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_subst3, fin_snoc_cons,
        fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← pairM_iff_realize, ← hasPairM_iff_realize, ← relMem_iff]
    have hhas (w k : M) := hasPair_of_sep hPy'a hG w k
    refine ⟨y', hy'_iff, (equinM_iff y' a).mpr ⟨g', (bijectionM_iff y' a g').mpr
      ⟨(funcOnM_iff y' a g').mpr
      ⟨fun _ hq ↦ relMem_sep_prod hG hq,
       fun w hw ↦ by
         by_cases hww : w = w₀
         · exact ⟨c₀, hc₀a_mem, (hhas w c₀).mpr ⟨hw, hc₀a_mem, .inl ⟨hww, rfl⟩⟩⟩
         · obtain ⟨k, hkb, hwk⟩ := hgf.2.1 w ((hy'_iff w).mp hw).1
           have hka : RelMem k a := ((hb' k).mp hkb).resolve_right fun hka ↦
             hww (hg'.2.1 w ((hy'_iff w).mp hw).1 w₀ hw₀y a ((hb' a).mpr (.inr rfl))
               (hka ▸ hwk) hgw₀a)
           exact ⟨k, hka, (hhas w k).mpr ⟨hw, hka, .inr ⟨hww, hwk⟩⟩⟩,
       fun w _ k₁ _ k₂ _ h1 h2 ↦ by
         rcases ((hhas w k₁).mp h1).2.2 with ⟨rfl, rfl⟩ | ⟨hwne1, hg1⟩ <;>
           rcases ((hhas w k₂).mp h2).2.2 with ⟨hw2, rfl⟩ | ⟨hwne2, hg2⟩
         · rfl
         · exact (hwne2 rfl).elim
         · exact (hwne1 hw2).elim
         · exact hgf.2.2 w ((hy'_iff w).mp ((hhas w k₁).mp h1).1).1 k₁
             ((hb' k₁).mpr (.inl ((hhas w k₁).mp h1).2.1)) k₂
             ((hb' k₂).mpr (.inl ((hhas w k₂).mp h2).2.1)) hg1 hg2⟩,
      fun w₁ hw₁ w₂ hw₂ k hk h1 h2 ↦ by
        rcases ((hhas w₁ k).mp h1).2.2 with ⟨hw1, hk1⟩ | ⟨_, hg1⟩ <;>
          rcases ((hhas w₂ k).mp h2).2.2 with ⟨hw2, hk2⟩ | ⟨_, hg2⟩
        · exact hw1.trans hw2.symm
        · exact (((hy'_iff w₂).mp hw₂).2 (hg'.2.1 w₂ ((hy'_iff w₂).mp hw₂).1 z₀ hz₀ c₀ hc₀b
            (hk1 ▸ hg2) hgz₀c₀)).elim
        · exact (((hy'_iff w₁).mp hw₁).2 (hg'.2.1 w₁ ((hy'_iff w₁).mp hw₁).1 z₀ hz₀ c₀ hc₀b
            (hk2 ▸ hg1) hgz₀c₀)).elim
        · exact hg'.2.1 w₁ ((hy'_iff w₁).mp hw₁).1 w₂ ((hy'_iff w₂).mp hw₂).1 k
            ((hb' k).mpr (.inl hk)) hg1 hg2,
      fun k hk ↦ by
        by_cases hkc : k = c₀
        · exact ⟨w₀, hw₀y', (hhas w₀ k).mpr ⟨hw₀y', hk, .inl ⟨rfl, hkc⟩⟩⟩
        · obtain ⟨w, hwy, hwk⟩ := hg'.2.2 k ((hb' k).mpr (.inl hk))
          have hwz : w ≠ z₀ := fun hEq ↦ hkc (hgf.2.2 z₀ hz₀ k ((hb' k).mpr (.inl hk)) c₀ hc₀b
            (hEq ▸ hwk) hgz₀c₀)
          have hww : w ≠ w₀ := fun hEq ↦ ha (hgf.2.2 w₀ hw₀y k ((hb' k).mpr (.inl hk)) a
            ((hb' a).mpr (.inr rfl)) (hEq ▸ hwk) hgw₀a ▸ hk)
          have hwy' : RelMem w y' := (hy'_iff w).mpr ⟨hwy, hwz⟩
          exact ⟨w, hwy', (hhas w k).mpr ⟨hwy', hk, .inr ⟨hww, hwk⟩⟩⟩⟩⟩⟩

private lemma zf_finite_strictLinOrd_iso {nM x r : M} (hn : IsFiniteOrdinalM nM)
    (hx : EquinM x nM) (hr : StrictLinOrdM x r) : ∃ h : M, OrdIsoM nM x r h := by
  obtain ⟨Px, hPx⟩ := zf_powerset x; rw [powersetM_iff] at hPx
  obtain ⟨Qn, hQn⟩ := zf_prod nM x; have hQn' := (prodM_iff nM x Qn).mp hQn
  obtain ⟨PQn, hPQn⟩ := zf_powerset Qn; rw [powersetM_iff] at hPQn
  let θ : Language.setTheory.BoundedFormula Empty 5 :=
    subsetFormula.substBound ![&4, &0] ⟹
      bdAllMem (&2) (equinFormula.substBound ![&5, &4] ⟹
        bdExMem (&3) (ordIsoFormula.substBound ![&4, &5, &1, &6]))
  have hθ (k : M) : θ.Realize Empty.elim (Fin.snoc ![nM, r, Px, PQn] k) ↔
      SubsetM k nM → ∀ y : M, RelMem y Px → EquinM y k →
        ∃ h : M, RelMem h PQn ∧ OrdIsoM k y r h := by
    simp only [θ, BoundedFormula.realize_imp, realize_bdAllMem, realize_bdExMem, realize_subst2,
      realize_subst4, fin_snoc_cons, fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, realize_subsetFormula_iff, realize_equinFormula_iff,
      realize_ordIsoFormula_iff, ← relMem_iff, subsetM_iff]
  have hiso : ∀ k : M, IsFiniteOrdinalM k → SubsetM k nM → ∀ y : M, RelMem y Px → EquinM y k →
      ∃ h : M, RelMem h PQn ∧ OrdIsoM k y r h := by
    intro k hk
    refine (hθ k).mp (zf_omega_induction θ ![nM, r, Px, PQn]
      (fun e he ↦ (hθ e).mpr fun hesub y hyPx hye ↦ ?_)
      (fun a b ha hab ih ↦ (hθ b).mpr fun hbsub y hyPx hyb ↦ ?_) k hk)
    · have hyE : EmptyM y := (emptyM_iff y).mpr fun w hw ↦ by
        obtain ⟨g, hg⟩ := (equinM_iff y e).mp hye
        obtain ⟨z, hz, _⟩ := ((funcOnM_iff y e g).mp ((bijectionM_iff y e g).mp hg).1).2.1 w hw
        exact (emptyM_iff e).mp he z hz
      obtain ⟨e', he'⟩ := zf_empty (M := M)
      exact ⟨e', (hPQn e').mpr fun p hp ↦ ((emptyM_iff e').mp he' p hp).elim,
        (bijectionM_iff e y e').mpr ⟨(funcOnM_iff e y e').mpr
          ⟨fun p hp ↦ ((emptyM_iff e').mp he' p hp).elim,
           fun i hi ↦ ((emptyM_iff e).mp he i hi).elim,
           fun i hi ↦ ((emptyM_iff e).mp he i hi).elim⟩,
         fun i₁ hi₁ ↦ ((emptyM_iff e).mp he i₁ hi₁).elim,
         fun w hw ↦ ((emptyM_iff y).mp hyE w hw).elim⟩,
        fun i hi ↦ ((emptyM_iff e).mp he i hi).elim⟩
    · have hab' := (succM_iff a b).mp hab
      have hasub : SubsetM a nM := (subsetM_iff a nM).mpr fun i hi ↦
        (subsetM_iff b nM).mp hbsub i ((hab' i).mpr (.inl hi))
      have ha_mem_n : RelMem a nM := (subsetM_iff b nM).mp hbsub a ((hab' a).mpr (.inr rfl))
      have hy_sub_x : ∀ w : M, RelMem w y → RelMem w x := (hPx y).mp hyPx
      have hry : StrictLinOrdM y r := strictLinOrd_subset hr hy_sub_x
      obtain ⟨g, hg⟩ := (equinM_iff y b).mp hyb
      have hyne : ∃ w : M, RelMem w y := by
        obtain ⟨w, hw, _⟩ := (bijectionM_iff y b g).mp hg |>.2.2 a ((hab' a).mpr (.inr rfl))
        exact ⟨w, hw⟩
      obtain ⟨z₀, hz₀y, hz₀max⟩ :=
        zf_finite_strictLinOrd_max (zf_omega_succ_fin ha hab) hyb hry hyne
      obtain ⟨y', hy'_iff, hy'a⟩ := zf_finite_bij_remove_any (zf_mem_irrefl a) hab hz₀y hg
      have hy'Px : RelMem y' Px := (hPx y').mpr fun w hw ↦ hy_sub_x w ((hy'_iff w).mp hw).1
      obtain ⟨h', hh'PQn, hh'iso⟩ := (hθ a).mp ih hasub y' hy'Px hy'a
      obtain ⟨pz₀, hpz₀⟩ := zf_pair a z₀
      obtain ⟨spz₀, hspz₀⟩ := zf_sing pz₀; have hspz₀' := (singM_iff pz₀ spz₀).mp hspz₀
      obtain ⟨h, hh⟩ := zf_binUnion h' spz₀; have hh'' := (binUnionM_iff h' spz₀ h).mp hh
      have hhPQn : RelMem h PQn := (hPQn h).mpr fun q hq ↦ by
        rcases (hh'' q).mp hq with hqh' | hqp
        · exact (hPQn h').mp hh'PQn q hqh'
        · rw [(hspz₀' q).mp hqp]
          exact relMem_of_hasPair (hQn'.1 a ha_mem_n z₀ (hy_sub_x z₀ hz₀y)) hpz₀
      have hhas (i w : M) : HasPairM h i w ↔ HasPairM h' i w ∨ (i = a ∧ w = z₀) := by
        rw [hasPairM_iff, hasPairM_iff]
        refine ⟨fun ⟨q, hq, hiw⟩ ↦ ?_, fun h0 ↦ h0.elim
          (fun ⟨q, hq, hiw⟩ ↦ ⟨q, (hh'' q).mpr (.inl hq), hiw⟩)
          (fun ⟨rfl, rfl⟩ ↦ ⟨pz₀, (hh'' pz₀).mpr (.inr ((hspz₀' pz₀).mpr rfl)), hpz₀⟩)⟩
        rcases (hh'' q).mp hq with hqh' | hqp
        · exact .inl ⟨q, hqh', hiw⟩
        · rw [(hspz₀' q).mp hqp] at hiw; exact .inr (zf_pair_inj hiw hpz₀)
      have hh'b := (bijectionM_iff a y' h').mp hh'iso.1
      have hh'f := (funcOnM_iff a y' h').mp hh'b.1
      have hh'_dom {i w : M} (hiw : HasPairM h' i w) : RelMem i a ∧ RelMem w y' := by
        obtain ⟨q, hq, hpiw⟩ := (hasPairM_iff h' i w).mp hiw
        obtain ⟨i', hi', w', hw', hpi'w'⟩ := hh'f.1 q hq
        obtain ⟨rfl, rfl⟩ := zf_pair_inj hpiw hpi'w'; exact ⟨hi', hw'⟩
      have hbij : BijectionM b y h := (bijectionM_iff b y h).mpr ⟨(funcOnM_iff b y h).mpr
        ⟨fun q hq ↦ by
          rcases (hh'' q).mp hq with hqh' | hqp
          · obtain ⟨i, hi, w, hw, hiw⟩ := hh'f.1 q hqh'
            exact ⟨i, (hab' i).mpr (.inl hi), w, ((hy'_iff w).mp hw).1, hiw⟩
          · rw [(hspz₀' q).mp hqp]; exact ⟨a, (hab' a).mpr (.inr rfl), z₀, hz₀y, hpz₀⟩,
         fun i hi ↦ by
           rcases (hab' i).mp hi with hia | rfl
           · obtain ⟨w, hw, hiw⟩ := hh'f.2.1 i hia
             exact ⟨w, ((hy'_iff w).mp hw).1, (hhas i w).mpr (.inl hiw)⟩
           · exact ⟨z₀, hz₀y, (hhas i z₀).mpr (.inr ⟨rfl, rfl⟩)⟩,
         fun i _ w₁ _ w₂ _ h1 h2 ↦ by
           rcases (hhas i w₁).mp h1 with h1' | ⟨rfl, rfl⟩ <;>
             rcases (hhas i w₂).mp h2 with h2' | ⟨hiEq, hw2Eq⟩
           · exact hh'f.2.2 i (hh'_dom h1').1 w₁ (hh'_dom h1').2 w₂ (hh'_dom h2').2 h1' h2'
           · exact (zf_mem_irrefl a (hiEq ▸ (hh'_dom h1').1)).elim
           · exact (zf_mem_irrefl i (hh'_dom h2').1).elim
           · exact hw2Eq.symm⟩,
        fun i₁ _ i₂ _ w _ h1 h2 ↦ by
          rcases (hhas i₁ w).mp h1 with h1' | ⟨rfl, rfl⟩ <;>
            rcases (hhas i₂ w).mp h2 with h2' | ⟨hi2, hw2⟩
          · exact hh'b.2.1 i₁ (hh'_dom h1').1 i₂ (hh'_dom h2').1 w (hh'_dom h1').2 h1' h2'
          · exact (((hy'_iff w).mp (hh'_dom h1').2).2 hw2).elim
          · exact (((hy'_iff w).mp (hh'_dom h2').2).2 rfl).elim
          · exact hi2.symm,
        fun w hw ↦ by
          by_cases hwz : w = z₀
          · exact ⟨a, (hab' a).mpr (.inr rfl), (hhas a w).mpr (.inr ⟨rfl, hwz⟩)⟩
          · obtain ⟨i, hia, hiw⟩ := hh'b.2.2 w ((hy'_iff w).mpr ⟨hw, hwz⟩)
            exact ⟨i, (hab' i).mpr (.inl hia), (hhas i w).mpr (.inl hiw)⟩⟩
      refine ⟨h, hhPQn, hbij, fun i _ j hj u hu v _ hiu hjv hij ↦ ?_⟩
      rcases (hab' j).mp hj with hja | rfl
      · have hia : RelMem i a := zf_omega_trans ha hja hij
        have hiu' : HasPairM h' i u :=
          ((hhas i u).mp hiu).resolve_right fun hEq ↦ zf_mem_irrefl a (hEq.1 ▸ hia)
        have hjv' : HasPairM h' j v :=
          ((hhas j v).mp hjv).resolve_right fun hEq ↦ zf_mem_irrefl a (hEq.1 ▸ hja)
        exact hh'iso.2 i hia j hja u (hh'_dom hiu').2 v (hh'_dom hjv').2 hiu' hjv' hij
      · have hiu' : HasPairM h' i u :=
          ((hhas i u).mp hiu).resolve_right fun hEq ↦ zf_mem_irrefl j (hEq.1 ▸ hij)
        have hvz : v = z₀ :=
          (((hhas j v).mp hjv).resolve_left fun hjv' ↦ zf_mem_irrefl j (hh'_dom hjv').1).2
        exact hvz ▸ (hz₀max u hu).resolve_left ((hy'_iff u).mp (hh'_dom hiu').2).2
  obtain ⟨h, _, hhiso⟩ :=
    hiso nM hn ((subsetM_iff nM nM).mpr fun _ h ↦ h) x ((hPx x).mpr fun _ h ↦ h) hx
  exact ⟨h, hhiso⟩

private lemma zf_ordIso_uniq_val {nM x r h₁ h₂ : M} (hn : IsFiniteOrdinalM nM)
    (hr : StrictLinOrdM x r) (h₁iso : OrdIsoM nM x r h₁) (h₂iso : OrdIsoM nM x r h₂) :
    ∀ i u₁ u₂ : M, RelMem i nM → RelMem u₁ x → RelMem u₂ x →
      HasPairM h₁ i u₁ → HasPairM h₂ i u₂ → u₁ = u₂ := by
  have hb₁ := (bijectionM_iff nM x h₁).mp h₁iso.1; have hb₂ := (bijectionM_iff nM x h₂).mp h₂iso.1
  have hf₁ := (funcOnM_iff nM x h₁).mp hb₁.1; have hf₂ := (funcOnM_iff nM x h₂).mp hb₂.1
  let ψ : Language.setTheory.BoundedFormula Empty 5 :=
    bdExMem (&0) (bdExMem (&0) (∼(&5 =' &6) ⊓
      hasPairFormula.substBound ![&1, &4, &5] ⊓ hasPairFormula.substBound ![&2, &4, &6]))
  obtain ⟨D, hD⟩ := zf_sep (k := 3) ψ ![x, h₁, h₂] nM
  have hD_iff (i : M) : RelMem i D ↔ RelMem i nM ∧ ∃ u₁ : M, RelMem u₁ x ∧
      ∃ u₂ : M, RelMem u₂ x ∧ u₁ ≠ u₂ ∧ HasPairM h₁ i u₁ ∧ HasPairM h₂ i u₂ := by
    refine (hD i).trans (and_congr_right fun _ ↦ ?_)
    simp only [ψ, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_subst3, fin_snoc_cons, fin_snoc_empty,
      realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← hasPairM_iff_realize, ← relMem_iff, and_assoc]
  have hEmpty : ¬ ∃ i : M, RelMem i D := by
    rintro ⟨i, hiD⟩
    obtain ⟨i₀, hi₀D, hi₀_min⟩ := zf_foundation ⟨i, hiD⟩
    obtain ⟨hi₀n, u₁, hu₁x, u₂, hu₂x, hne, h1u, h2u⟩ := (hD_iff i₀).mp hi₀D
    have hlt_eq {j : M} (hji₀ : RelMem j i₀) : ∀ v : M, RelMem v x →
        (HasPairM h₁ j v ↔ HasPairM h₂ j v) := by
      have hjn : RelMem j nM := zf_omega_trans hn hi₀n hji₀
      obtain ⟨v₁, hv₁x, hv₁⟩ := hf₁.2.1 j hjn; obtain ⟨v₂, hv₂x, hv₂⟩ := hf₂.2.1 j hjn
      have hvEq : v₁ = v₂ := by
        by_contra hvne
        exact hi₀_min j hji₀ ((hD_iff j).mpr ⟨hjn, v₁, hv₁x, v₂, hv₂x, hvne, hv₁, hv₂⟩)
      intro v hvx
      exact ⟨fun h1v ↦ (hf₁.2.2 j hjn v hvx v₁ hv₁x h1v hv₁).symm ▸ hvEq ▸ hv₂,
        fun h2v ↦ (hf₂.2.2 j hjn v hvx v₂ hv₂x h2v hv₂).symm ▸ hvEq.symm ▸ hv₁⟩
    have hnotlt {j₁ j₂ v₁ v₂ : M} (hj₁ : OrdIsoM nM x r j₁) (hj₂ : OrdIsoM nM x r j₂)
        (hv₁x : RelMem v₁ x) (hv₂x : RelMem v₂ x)
        (h1v : HasPairM j₁ i₀ v₁) (h2v : HasPairM j₂ i₀ v₂) (hord : HasPairM r v₁ v₂)
        (hagree : ∀ j : M, RelMem j i₀ → ∀ v : M, RelMem v x →
          (HasPairM j₁ j v ↔ HasPairM j₂ j v)) : False := by
      have jb₁ := (bijectionM_iff nM x j₁).mp hj₁.1; have jb₂ := (bijectionM_iff nM x j₂).mp hj₂.1
      obtain ⟨k, hkn, hk⟩ := jb₂.2.2 v₁ hv₁x
      rcases zf_omega_trichotomy (isFiniteOrdinal_mem hn hkn) (isFiniteOrdinal_mem hn hi₀n) with
          hki | hkEq | hik
      · have h1k : HasPairM j₁ k v₁ := (hagree k hki v₁ hv₁x).mpr hk
        exact zf_mem_irrefl k (jb₁.2.1 k hkn i₀ hi₀n v₁ hv₁x h1k h1v ▸ hki)
      · exact hr.1 v₁ hv₁x (((funcOnM_iff nM x j₂).mp jb₂.1).2.2 i₀ hi₀n v₁ hv₁x v₂ hv₂x
          (hkEq ▸ hk) h2v ▸ hord)
      · exact strictLinOrd_asym hr hv₁x hv₂x hord
          (hj₂.2 i₀ hi₀n k hkn v₂ hv₂x v₁ hv₁x h2v hk hik)
    rcases hr.2.2 u₁ hu₁x u₂ hu₂x with h12 | rfl | h21
    · exact hnotlt h₁iso h₂iso hu₁x hu₂x h1u h2u h12 fun j hj v hv ↦ hlt_eq hj v hv
    · exact hne rfl
    · exact hnotlt h₂iso h₁iso hu₂x hu₁x h2u h1u h21 fun j hj v hv ↦ (hlt_eq hj v hv).symm
  intro i u₁ u₂ hin hu₁ hu₂ h1u h2u; by_contra hne
  exact hEmpty ⟨i, (hD_iff i).mpr ⟨hin, u₁, hu₁, u₂, hu₂, hne, h1u, h2u⟩⟩

/-- **§3 Sock Geometry over Linearly Ordered Base Spaces (`conway_dividing.tex:254`)**:
inside any model of `zfTheory`, for any finite ordinal `nM`, sock division by `nM` implies every
`nM`-sock bundle over a linearly ordered base `(A, R)` is trivializable. -/
theorem zf_sockBundle_trivializable_of_linearOrder {nM : M} (hn : IsFiniteOrdinalM nM) :
    sockDivisionAtFormula.Realize Empty.elim ![nM] →
      linearOrderSockBundleTrivializableAtFormula.Realize Empty.elim ![nM] := by
  intro hdiv
  refine (realize_linearOrderSockBundleTrivializableAtFormula_iff nM).mpr fun A R X hR hX ↦ ?_
  by_cases hn0 : EmptyM nM
  · exact zf_trivializable_empty hn0 hX
  have hX' := (sockBundleM_iff nM A X).mp hX; have hR' := (linearOrderM_iff A R).mp hR
  obtain ⟨U, hU⟩ := zf_familyUnion_exists hX; have hU' := (familyUnionM_iff A X U).mp hU
  obtain ⟨P, hP⟩ := zf_prod A nM; have hP' := (prodM_iff A nM P).mp hP
  obtain ⟨e, he⟩ := (equinM_iff U P).mp
    ((realize_mulEqRepeatedAddAtFormula_iff nM).mp
      (zf_sockDivision_imp_mulEqRepeatedAdd nM hdiv) A X U P hX hU hP)
  have he' := (bijectionM_iff U P e).mp he; have hef := (funcOnM_iff U P e).mp he'.1
  obtain ⟨UU, hUU⟩ := zf_prod U U
  let φU : Language.setTheory.BoundedFormula Empty 8 :=
    bdExMem (&3) (bdExMem (&3) (isKuratowskiPairFormula.substBound ![&8, &9, &7] ⊓
      bdExMem (&2) (bdExMem (&2) (hasPairFormula.substBound ![&4, &8, &10] ⊓
        hasPairFormula.substBound ![&4, &9, &11] ⊓
        bdExMem (&0) (bdExMem (&1) (bdExMem (&0) (bdExMem (&1)
          (isKuratowskiPairFormula.substBound ![&12, &13, &10] ⊓
           isKuratowskiPairFormula.substBound ![&14, &15, &11] ⊓
           ((hasPairFormula.substBound ![&5, &12, &14] ⊓ ∼(&12 =' &14)) ⊔
            ((&12 =' &14) ⊓ memFormula (&13) (&15)))))))))))
  obtain ⟨rU, hrU⟩ := zf_sep (k := 6) φU ![A, nM, P, U, e, R] UU
  have hFr (q : M) : RelMem q rU ↔ RelMem q UU ∧ ∃ z₁ : M, RelMem z₁ U ∧
      ∃ z₂ : M, RelMem z₂ U ∧ PairM z₁ z₂ q ∧ ∃ p₁ : M, RelMem p₁ P ∧ ∃ p₂ : M, RelMem p₂ P ∧
        HasPairM e z₁ p₁ ∧ HasPairM e z₂ p₂ ∧ ∃ a₁ : M, RelMem a₁ A ∧ ∃ k₁ : M, RelMem k₁ nM ∧
          ∃ a₂ : M, RelMem a₂ A ∧ ∃ k₂ : M, RelMem k₂ nM ∧ PairM a₁ k₁ p₁ ∧ PairM a₂ k₂ p₂ ∧
            ((HasPairM R a₁ a₂ ∧ a₁ ≠ a₂) ∨ (a₁ = a₂ ∧ RelMem k₁ k₂)) := by
    refine (hrU q).trans (and_congr_right fun _ ↦ ?_)
    simp only [φU, realize_bdExMem, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_memFormula,
      realize_subst3, fin_snoc_cons, fin_snoc_empty, realize_bvar_M, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize, ← hasPairM_iff_realize,
      ← relMem_iff, and_assoc]
  have hhasr (z₁ z₂ : M) := hasPair_of_sep hUU hFr z₁ z₂
  have hSLO : StrictLinOrdM U rU := by
    refine ⟨fun z hz hrzz ↦ ?_, fun z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h23 ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    · obtain ⟨_, _, p₁, hp₁, p₂, hp₂, he₁, he₂, a₁, _, k₁, _, a₂, _, k₂, _, hp₁p, hp₂p, hord⟩ :=
        (hhasr z z).mp hrzz
      obtain rfl := hef.2.2 z hz p₁ hp₁ p₂ hp₂ he₁ he₂
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hp₁p hp₂p
      rcases hord with ⟨_, hne⟩ | ⟨_, hkk⟩
      · exact hne rfl
      · exact zf_mem_irrefl k₁ hkk
    · obtain ⟨_, _, p₁, hp₁, p₂, hp₂, he₁, he₂, a₁, ha₁, k₁, hk₁, a₂, ha₂, k₂, hk₂,
        hp₁p, hp₂p, h12o⟩ := (hhasr z₁ z₂).mp h12
      obtain ⟨_, _, p₂', hp₂', p₃, hp₃, he₂', he₃, a₂', ha₂', k₂', hk₂', a₃, ha₃, k₃, hk₃,
        hp₂'p, hp₃p, h23o⟩ := (hhasr z₂ z₃).mp h23
      obtain rfl := hef.2.2 z₂ hz₂ p₂ hp₂ p₂' hp₂' he₂ he₂'
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hp₂p hp₂'p
      refine (hhasr z₁ z₃).mpr ⟨hz₁, hz₃, p₁, hp₁, p₃, hp₃, he₁, he₃, a₁, ha₁, k₁, hk₁, a₃, ha₃,
        k₃, hk₃, hp₁p, hp₃p, ?_⟩
      rcases h12o with ⟨hR₁₂, hne₁₂⟩ | ⟨rfl, hk₁₂⟩ <;>
        rcases h23o with ⟨hR₂₃, hne₂₃⟩ | ⟨rfl, hk₂₃⟩
      · exact .inl ⟨hR'.2.2.2.1 a₁ ha₁ a₂ ha₂ a₃ ha₃ hR₁₂ hR₂₃,
          fun hEq ↦ hne₁₂ (hR'.2.2.1 a₁ ha₁ a₂ ha₂ hR₁₂ (hEq ▸ hR₂₃))⟩
      · exact .inl ⟨hR₁₂, hne₁₂⟩
      · exact .inl ⟨hR₂₃, hne₂₃⟩
      · exact .inr ⟨rfl, zf_omega_trans (isFiniteOrdinal_mem hn hk₃) hk₂₃ hk₁₂⟩
    · obtain ⟨p₁, hp₁, he₁⟩ := hef.2.1 z₁ hz₁; obtain ⟨p₂, hp₂, he₂⟩ := hef.2.1 z₂ hz₂
      obtain ⟨a₁, ha₁, k₁, hk₁, hp₁p⟩ := hP'.2 p₁ hp₁
      obtain ⟨a₂, ha₂, k₂, hk₂, hp₂p⟩ := hP'.2 p₂ hp₂
      by_cases haEq : a₁ = a₂
      · subst haEq
        rcases zf_omega_trichotomy (isFiniteOrdinal_mem hn hk₁) (isFiniteOrdinal_mem hn hk₂) with
            hk₁₂ | rfl | hk₂₁
        · exact .inl ((hhasr z₁ z₂).mpr ⟨hz₁, hz₂, p₁, hp₁, p₂, hp₂, he₁, he₂, a₁, ha₁, k₁, hk₁,
            a₁, ha₁, k₂, hk₂, hp₁p, hp₂p, .inr ⟨rfl, hk₁₂⟩⟩)
        · exact .inr (.inl (he'.2.1 z₁ hz₁ z₂ hz₂ p₁ hp₁ he₁ (zf_pair_uniq hp₁p hp₂p ▸ he₂)))
        · exact .inr (.inr ((hhasr z₂ z₁).mpr ⟨hz₂, hz₁, p₂, hp₂, p₁, hp₁, he₂, he₁, a₁, ha₁,
            k₂, hk₂, a₁, ha₁, k₁, hk₁, hp₂p, hp₁p, .inr ⟨rfl, hk₂₁⟩⟩))
      · rcases hR'.2.2.2.2 a₁ ha₁ a₂ ha₂ with hR₁₂ | hR₂₁
        · exact .inl ((hhasr z₁ z₂).mpr ⟨hz₁, hz₂, p₁, hp₁, p₂, hp₂, he₁, he₂, a₁, ha₁, k₁, hk₁,
            a₂, ha₂, k₂, hk₂, hp₁p, hp₂p, .inl ⟨hR₁₂, haEq⟩⟩)
        · exact .inr (.inr ((hhasr z₂ z₁).mpr ⟨hz₂, hz₁, p₂, hp₂, p₁, hp₁, he₂, he₁, a₂, ha₂,
            k₂, hk₂, a₁, ha₁, k₁, hk₁, hp₂p, hp₁p, .inl ⟨hR₂₁, Ne.symm haEq⟩⟩))
  obtain ⟨UP, hUP⟩ := zf_prod U P; obtain ⟨nU, hnU⟩ := zf_prod nM U
  have hnU' := (prodM_iff nM U nU).mp hnU
  obtain ⟨PnU, hPnU⟩ := zf_powerset nU; rw [powersetM_iff] at hPnU
  obtain ⟨PU, hPU⟩ := zf_powerset U; rw [powersetM_iff] at hPU
  let φf : Language.setTheory.BoundedFormula Empty 10 :=
    bdExMem (&0) (bdExMem (&1) (isKuratowskiPairFormula.substBound ![&10, &11, &9] ⊓
      bdExMem (&2) (bdExMem (&3) (bdExMem (&5)
        (hasPairFormula.substBound ![&4, &12, &14] ⊓ memFormula (&10) (&14) ⊓
          isKuratowskiPairFormula.substBound ![&12, &13, &11] ⊓
          bdExMem (&6) (ordIsoFormula.substBound ![&3, &14, &7, &15] ⊓
            hasPairFormula.substBound ![&15, &13, &10]))))))
  obtain ⟨f, hf⟩ := zf_sep (k := 8) φf ![U, P, A, nM, X, PU, PnU, rU] UP
  have hFf (q : M) : RelMem q f ↔ RelMem q UP ∧ ∃ z : M, RelMem z U ∧ ∃ p : M, RelMem p P ∧
      PairM z p q ∧ ∃ a : M, RelMem a A ∧ ∃ k : M, RelMem k nM ∧ ∃ x : M, RelMem x PU ∧
        HasPairM X a x ∧ RelMem z x ∧ PairM a k p ∧
        ∃ h : M, RelMem h PnU ∧ OrdIsoM nM x rU h ∧ HasPairM h k z := by
    refine (hf q).trans (and_congr_right fun _ ↦ ?_)
    simp only [φf, realize_bdExMem, BoundedFormula.realize_inf, realize_memFormula,
      realize_subst3, realize_subst4, fin_snoc_cons, fin_snoc_empty, realize_bvar_M,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize,
      ← hasPairM_iff_realize, realize_ordIsoFormula_iff, ← relMem_iff, and_assoc]
  have hhasf (z p : M) := hasPair_of_sep hUP hFf z p
  have hx_iso {a x : M} (ha : RelMem a A) (hax : HasPairM X a x) :
      RelMem x PU ∧ StrictLinOrdM x rU ∧ ∃ h : M, RelMem h PnU ∧ OrdIsoM nM x rU h := by
    have hxU : ∀ w : M, RelMem w x → RelMem w U := fun w hw ↦ (hU' w).mpr ⟨a, ha, x, hax, hw⟩
    have hrx : StrictLinOrdM x rU := strictLinOrd_subset hSLO hxU
    obtain ⟨h, hh⟩ := zf_finite_strictLinOrd_iso hn (hX'.2.2.2.2 a ha x hax) hrx
    have hhPnU : RelMem h PnU := (hPnU h).mpr fun q hq ↦ by
      obtain ⟨k, hk, w, hw, hkw⟩ :=
        ((funcOnM_iff nM x h).mp ((bijectionM_iff nM x h).mp hh.1).1).1 q hq
      exact relMem_of_hasPair (hnU'.1 k hk w (hxU w hw)) hkw
    exact ⟨(hPU x).mpr hxU, hrx, h, hhPnU, hh⟩
  have hbij : BijectionM U P f := (bijectionM_iff U P f).mpr ⟨(funcOnM_iff U P f).mpr
    ⟨fun _ hq ↦ relMem_sep_prod hFf hq,
     fun z hz ↦ by
       obtain ⟨a, ha, x, hax, hzx⟩ := (hU' z).mp hz
       obtain ⟨hxPU, _, h, hhPnU, hhiso⟩ := hx_iso ha hax
       obtain ⟨k, hk, hkz⟩ := ((bijectionM_iff nM x h).mp hhiso.1).2.2 z hzx
       obtain ⟨p, hp⟩ := zf_pair a k; have hpP := relMem_of_hasPair (hP'.1 a ha k hk) hp
       exact ⟨p, hpP, (hhasf z p).mpr ⟨hz, hpP, a, ha, k, hk, x, hxPU, hax, hzx, hp,
         h, hhPnU, hhiso, hkz⟩⟩,
     fun z hz p₁ hp₁ p₂ hp₂ hf1 hf2 ↦ by
       obtain ⟨_, _, a₁, ha₁, k₁, hk₁, x₁, _, hax₁, hzx₁, hp₁p, h₁, _, h₁iso, h₁k⟩ :=
         (hhasf z p₁).mp hf1
       obtain ⟨_, _, a₂, ha₂, k₂, hk₂, x₂, _, hax₂, hzx₂, hp₂p, h₂, _, h₂iso, h₂k⟩ :=
         (hhasf z p₂).mp hf2
       have haEq : a₁ = a₂ := by
         by_contra hne; exact hX'.2.2.2.1 a₁ ha₁ a₂ ha₂ hne x₁ x₂ hax₁ hax₂ z hzx₁ hzx₂
       subst haEq; obtain rfl := hX'.2.2.1 a₁ ha₁ x₁ x₂ hax₁ hax₂
       have hrx : StrictLinOrdM x₁ rU := strictLinOrd_subset hSLO fun w hw ↦
         (hU' w).mpr ⟨a₁, ha₁, x₁, hax₁, hw⟩
       have hkEq : k₁ = k₂ := by
         by_contra hkne
         obtain ⟨u, hux, h₂u⟩ := ((funcOnM_iff nM x₁ h₂).mp
           ((bijectionM_iff nM x₁ h₂).mp h₂iso.1).1).2.1 k₁ hk₁
         have huEq := zf_ordIso_uniq_val hn hrx h₂iso h₁iso k₁ u z hk₁ hux hzx₁ h₂u h₁k
         exact hkne (((bijectionM_iff nM x₁ h₂).mp h₂iso.1).2.1 k₁ hk₁ k₂ hk₂ z hzx₁
           (huEq ▸ h₂u) h₂k)
       subst hkEq; exact zf_pair_uniq hp₁p hp₂p⟩,
    fun z₁ hz₁ z₂ hz₂ p hp hf1 hf2 ↦ by
      obtain ⟨_, _, a₁, ha₁, k₁, _, x₁, _, hax₁, hzx₁, hp₁p, h₁, _, h₁iso, h₁k⟩ :=
        (hhasf z₁ p).mp hf1
      obtain ⟨_, _, a₂, ha₂, k₂, _, x₂, _, hax₂, hzx₂, hp₂p, h₂, _, h₂iso, h₂k⟩ :=
        (hhasf z₂ p).mp hf2
      obtain ⟨rfl, rfl⟩ := zf_pair_inj hp₁p hp₂p
      obtain rfl := hX'.2.2.1 a₁ ha₁ x₁ x₂ hax₁ hax₂
      have hrx : StrictLinOrdM x₁ rU := strictLinOrd_subset hSLO fun w hw ↦
        (hU' w).mpr ⟨a₁, ha₁, x₁, hax₁, hw⟩
      exact zf_ordIso_uniq_val hn hrx h₁iso h₂iso k₁ z₁ z₂ ‹_› hzx₁ hzx₂ h₁k h₂k,
    fun p hp ↦ by
      obtain ⟨a, ha, k, hk, hap⟩ := hP'.2 p hp; obtain ⟨x, hax⟩ := hX'.2.1 a ha
      obtain ⟨hxPU, _, h, hhPnU, hhiso⟩ := hx_iso ha hax
      obtain ⟨z, hzx, hkz⟩ :=
        ((funcOnM_iff nM x h).mp ((bijectionM_iff nM x h).mp hhiso.1).1).2.1 k hk
      have hzU : RelMem z U := (hU' z).mpr ⟨a, ha, x, hax, hzx⟩
      exact ⟨z, hzU, (hhasf z p).mpr ⟨hzU, hp, a, ha, k, hk, x, hxPU, hax, hzx, hap,
        h, hhPnU, hhiso, hkz⟩⟩⟩
  refine (trivializableSockBundleM_iff nM A X).mpr ⟨U, P, f, hU, hP, hbij,
    fun a ha x z hzx hax ↦ ?_⟩
  obtain ⟨hxPU, _, h, hhPnU, hhiso⟩ := hx_iso ha hax
  obtain ⟨k, hk, hkz⟩ := ((bijectionM_iff nM x h).mp hhiso.1).2.2 z hzx
  obtain ⟨p, hp⟩ := zf_pair a k; have hpP := relMem_of_hasPair (hP'.1 a ha k hk) hp
  exact ⟨k, hk, p, hp, (hhasf z p).mpr ⟨(hU' z).mpr ⟨a, ha, x, hax, hzx⟩, hpP, a, ha, k, hk, x,
    hxPU, hax, hzx, hp, h, hhPnU, hhiso, hkz⟩⟩

/-- **Syntactic §3 sock geometry theorem (`conway_dividing.tex:254`)**: `zfTheory` proves
`sockDivisionSentence n ⟹ linearOrderSockBundleTrivializableSentence n` for every `n : ℕ`. -/
theorem provable_sockDivision_imp_linearOrder_trivializable (n : ℕ) :
    Theory.Provable zfTheory
      (sockDivisionSentence n ⟹ linearOrderSockBundleTrivializableSentence n) :=
  zf_provable_imp fun M _ _ hsock ↦
    (realize_linearOrderSockBundleTrivializableSentence_iff M n).mpr fun nM hnM ↦
      (realize_linearOrderSockBundleTrivializableAtFormula_iff nM).mp <|
        zf_sockBundle_trivializable_of_linearOrder (isFiniteOrdinal_of_nat hnM) <|
          (realize_sockDivisionAtFormula_iff nM).mpr
            ((realize_sockDivisionSentence_iff M n).mp hsock nM hnM)

end LinearOrderTrivialization

/-! ### 6. Strong and Weak Divisibility (§3, lines 262–268) -/

section Divisibility
variable {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfTheory]

/-- Every strongly `nM`-divisible set in a model of `zfTheory` is weakly `nM`-divisible
(§3, line 268). -/
theorem zf_strongImpWeakDivisible (nM : M) :
    ∀ A : M, IsStronglyDivisibleM nM A → IsWeaklyDivisibleM nM A := by
  intro A hStrong
  obtain ⟨B, P, hP, hAP⟩ := (isStronglyDivisibleM_iff nM A).mp hStrong
  obtain ⟨X, hX, hU⟩ := zf_trivialSockBundle_exists nM B P hP
  exact (isWeaklyDivisibleM_iff nM A).mpr ⟨B, X, P, hX, hU, hAP⟩

/-- Syntactic provability of `strongImpWeakDivisibleSentence n` in `zfTheory` (§3, line 268). -/
theorem provable_strongImpWeakDivisible (n : ℕ) :
    Theory.Provable zfTheory (strongImpWeakDivisibleSentence n) :=
  zf_provable_of_semantic fun M _ _ ↦ (realize_strongImpWeakDivisibleSentence_iff M n).mpr
    fun nM _ ↦ zf_strongImpWeakDivisible nM

/-- If multiplication by `nM` equals repeated addition of `nM`, then strong and weak divisibility
by `nM` coincide (§3, line 268). -/
theorem zf_mulEqRepeatedAdd_imp_strongIffWeakDivisible (nM : M) :
    mulEqRepeatedAddAtFormula.Realize Empty.elim ![nM] →
      ∀ A : M, IsStronglyDivisibleM nM A ↔ IsWeaklyDivisibleM nM A := by
  intro hmul A
  have hmul' := (realize_mulEqRepeatedAddAtFormula_iff nM).mp hmul
  refine ⟨zf_strongImpWeakDivisible nM A, fun hWeak ↦ ?_⟩
  obtain ⟨B, X, U, hX, hU, hAU⟩ := (isWeaklyDivisibleM_iff nM A).mp hWeak
  obtain ⟨P, hP⟩ := zf_prod B nM
  exact (isStronglyDivisibleM_iff nM A).mpr ⟨B, P, hP, zf_bij_trans hAU (hmul' B X U P hX hU hP)⟩

/-- Inside any model of `zfTheory`, sock division by `nM` implies that strong and weak
divisibility by `nM` coincide (§3, line 268). -/
theorem zf_sockDivision_imp_strongIffWeakDivisible (nM : M) :
    sockDivisionAtFormula.Realize Empty.elim ![nM] →
      ∀ A : M, IsStronglyDivisibleM nM A ↔ IsWeaklyDivisibleM nM A :=
  fun hdiv ↦ zf_mulEqRepeatedAdd_imp_strongIffWeakDivisible nM
    (zf_sockDivision_imp_mulEqRepeatedAdd nM hdiv)

/-- Syntactic provability of `sockDivisionSentence n ⟹ strongIffWeakDivisibleSentence n` in
`zfTheory` (§3, line 268). -/
theorem provable_sockDivision_imp_strongIffWeakDivisible (n : ℕ) :
    Theory.Provable zfTheory (sockDivisionSentence n ⟹ strongIffWeakDivisibleSentence n) :=
  zf_provable_imp fun M _ _ hsock ↦ (realize_strongIffWeakDivisibleSentence_iff M n).mpr
    fun nM hnM ↦ zf_sockDivision_imp_strongIffWeakDivisible nM <|
      (realize_sockDivisionAtFormula_iff nM).mpr
        ((realize_sockDivisionSentence_iff M n).mp hsock nM hnM)

/-- Syntactic unconditional `n = 1` equivalence of strong and weak divisibility (§2–§3). -/
theorem provable_strongIffWeakDivisible_one :
    Theory.Provable zfTheory (strongIffWeakDivisibleSentence 1) :=
  .mp (provable_sockDivision_imp_strongIffWeakDivisible 1) provable_sockDivision_one

end Divisibility

end Papers.arxiv_2309_11634
