module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, Alexander V. Gheorghiu, David J.
   Pym, "Proof-theoretic Semantics for the Logic of Bunched Implications", arXiv:2311.16719
   (v2), https://arxiv.org/abs/2311.16719v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16719.BaseSemantics

/-!
# Rule-Based Access Control Policies in BunchedFlix

Formalization of Section 3.4 (`sec:eg-access-control`) of *Proof-theoretic Semantics for the
Logic of Bunched Implications* (`arXiv:2311.16719v2`): the *BunchedFlix* access-control example
illustrating resource-sensitive sharing and separation under standard Lean axioms.

## Main declarations

- `BunchedFlixAtom`, `tokenBunch`, `bunchedFlixBase`: denumerable platform atom alphabet,
  multiplicative token bunches `p^k`, and the BunchedFlix access-control base.
- Positive judgments (`alice_member_supports_a`, `alice_member_supports_b`,
  `alice_member_supports_c`, `alice_member_supports_a_and_c`, `alice_nonmember_supports_a`)
  and general `k`-token counterparts.
- `setAdd`, `bunchedFlixVal`, `denote`, `bunchedFlixBasePlus`: semantic interpretation in
  `Set (ℕ × ℕ)` establishing soundness of `BaseDerives bunchedFlixBasePlus`.
- Negative judgments (`alice_member_not_supports_a_mand_c`, `alice_nonmember_not_supports_b`,
  `alice_nonmember_not_supports_c`) and general counterparts.

## Source correspondence

- `manuscript.tex` (`sec:eg-access-control`, lines 1111–1141):
  policy base (line 1128), user access judgments (lines 1130–1133), and the `a ∧ c` vs.
  `a * c` contrast for Alice with 4 tokens (line 1135).

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_16719

/-! ### BunchedFlix Atoms, Token Bunches, and Policy Base -/

/-- Denumerable atom alphabet for the BunchedFlix access-control model, containing films `a`, `b`,
`c`, membership `m`, token `p`, and infinitely many fresh auxiliary atoms `other n`. -/
inductive BunchedFlixAtom : Type
  | a
  | b
  | c
  | m
  | p
  | other (n : ℕ)
  deriving DecidableEq

/-- `BunchedFlixAtom` is inhabited by `a`. -/
instance instInhabitedBunchedFlixAtom : Inhabited BunchedFlixAtom := ⟨.a⟩

/-- The `k`-fold multiplicative token bunch `p^k = p , ... , p`, with `p^0 = ∅_×` and
`p^1 = p`. -/
def tokenBunch : ℕ → Bunch BunchedFlixAtom
  | 0 => .munit
  | 1 => .leaf .p
  | n + 2 => .mcomma (tokenBunch (n + 1)) (.leaf .p)

/-- Zero tokens form the multiplicative unit `∅_×`. -/
@[simp] theorem tokenBunch_zero : tokenBunch 0 = .munit := rfl

/-- One token is the atomic leaf `p`. -/
@[simp] theorem tokenBunch_one : tokenBunch 1 = .leaf .p := rfl

/-- Adding a token for `k = n + 1 ≥ 1` combines `p^(n+1)` and `p` multiplicatively. -/
@[simp] theorem tokenBunch_succ_succ (n : ℕ) :
    tokenBunch (n + 2) = .mcomma (tokenBunch (n + 1)) (.leaf .p) := rfl

/-- Two tokens form `p , p`. -/
theorem tokenBunch_two : tokenBunch 2 = .mcomma (.leaf .p) (.leaf .p) := rfl

/-- Three tokens form `(p , p) , p`. -/
theorem tokenBunch_three :
    tokenBunch 3 = .mcomma (.mcomma (.leaf .p) (.leaf .p)) (.leaf .p) := rfl

/-- Four tokens form `((p , p) , p) , p`. -/
theorem tokenBunch_four :
    tokenBunch 4 = .mcomma (.mcomma (.mcomma (.leaf .p) (.leaf .p)) (.leaf .p)) (.leaf .p) := rfl

/-- The BunchedFlix access-control base specifying rules for watching films `a`, `b`, and `c`
using membership `m` and token bunches `p^k`. -/
def bunchedFlixBase : Base BunchedFlixAtom :=
  {r | r = AtRule.ofList [] ⟨.leaf .m, .a⟩ ∨
       (∃ k ≥ 3, r = AtRule.ofList [] ⟨tokenBunch k, .a⟩) ∨
       r = AtRule.ofList [] ⟨.leaf .m, .b⟩ ∨
       (∃ k ≥ 2, r = AtRule.ofList [] ⟨.acomma (.leaf .m) (tokenBunch k), .c⟩)}

/-- Membership characterization for `bunchedFlixBase`. -/
theorem mem_bunchedFlixBase_iff (r : AtRule BunchedFlixAtom) :
    r ∈ bunchedFlixBase ↔
      r = AtRule.ofList [] ⟨.leaf .m, .a⟩ ∨
      (∃ k ≥ 3, r = AtRule.ofList [] ⟨tokenBunch k, .a⟩) ∨
      r = AtRule.ofList [] ⟨.leaf .m, .b⟩ ∨
      (∃ k ≥ 2, r = AtRule.ofList [] ⟨.acomma (.leaf .m) (tokenBunch k), .c⟩) :=
  Iff.rfl

/-- Members may watch film `a`. -/
theorem mem_bunchedFlixBase_m_a : AtRule.ofList [] ⟨.leaf .m, .a⟩ ∈ bunchedFlixBase :=
  Or.inl rfl

/-- Users with at least `3` tokens may watch film `a`. -/
theorem mem_bunchedFlixBase_tokens_a {k : ℕ} (hk : 3 ≤ k) :
    AtRule.ofList [] ⟨tokenBunch k, .a⟩ ∈ bunchedFlixBase :=
  Or.inr (Or.inl ⟨k, hk, rfl⟩)

/-- Members may watch film `b`. -/
theorem mem_bunchedFlixBase_m_b : AtRule.ofList [] ⟨.leaf .m, .b⟩ ∈ bunchedFlixBase :=
  Or.inr (Or.inr (Or.inl rfl))

/-- Members with at least `2` tokens may watch film `c`. -/
theorem mem_bunchedFlixBase_m_tokens_c {k : ℕ} (hk : 2 ≤ k) :
    AtRule.ofList [] ⟨.acomma (.leaf .m) (tokenBunch k), .c⟩ ∈ bunchedFlixBase :=
  Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩))

/-! ### Positive Access-Control Judgments -/

/-- Any BunchedFlix member with `k` tokens has the right to watch film `a`. -/
theorem bunchedFlix_member_supports_a (k : ℕ) :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole)
      (.leaf (.atom .m)) (.atom .a) := by
  intro X hBX U hU
  rw [supportsBunch_leaf_iff, supportsFormula_atom_iff] at hU
  rw [supportsFormula_atom_iff, CtxBunch.plug_acommaRight, CtxBunch.plug_hole]
  have hma : BaseDerives X (.leaf .m) .a := BaseDerives.of_axiom (hBX mem_bunchedFlixBase_m_a)
  exact BaseDerives.weak_acomma_left (tokenBunch k) (BaseDerives.cut_top hU hma)

/-- Any BunchedFlix member with `k` tokens has the right to watch film `b`. -/
theorem bunchedFlix_member_supports_b (k : ℕ) :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole)
      (.leaf (.atom .m)) (.atom .b) := by
  intro X hBX U hU
  rw [supportsBunch_leaf_iff, supportsFormula_atom_iff] at hU
  rw [supportsFormula_atom_iff, CtxBunch.plug_acommaRight, CtxBunch.plug_hole]
  have hmb : BaseDerives X (.leaf .m) .b := BaseDerives.of_axiom (hBX mem_bunchedFlixBase_m_b)
  exact BaseDerives.weak_acomma_left (tokenBunch k) (BaseDerives.cut_top hU hmb)

/-- Any BunchedFlix member with at least `2` tokens has the right to watch film `c`. -/
theorem bunchedFlix_member_supports_c {k : ℕ} (hk : 2 ≤ k) :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole)
      (.leaf (.atom .m)) (.atom .c) := by
  intro X hBX U hU
  rw [supportsBunch_leaf_iff, supportsFormula_atom_iff] at hU
  rw [supportsFormula_atom_iff, CtxBunch.plug_acommaRight, CtxBunch.plug_hole]
  have hmc : BaseDerives X (.acomma (.leaf .m) (tokenBunch k)) .c :=
    BaseDerives.of_axiom (hBX (mem_bunchedFlixBase_m_tokens_c hk))
  have hcm : BaseDerives X (.acomma (tokenBunch k) (.leaf .m)) .c :=
    BaseDerives.of_bunchEquiv (BunchEquiv.acomma_comm _ _) hmc
  exact BaseDerives.cut (.acommaRight (tokenBunch k) .hole) hU hcm

/-- Any BunchedFlix member with at least `2` tokens supports the additive conjunction `a ∧ c`,
representing the ability to choose either film `a` or film `c` in a single transaction. -/
theorem bunchedFlix_member_supports_a_and_c {k : ℕ} (hk : 2 ≤ k) :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole)
      (.leaf (.atom .m)) (.and (.atom .a) (.atom .c)) := by
  intro X hBX U hU
  rw [supportsBunch_leaf_iff, supportsFormula_atom_iff] at hU
  rw [supportsFormula_and_iff, CtxBunch.plug_acommaRight, CtxBunch.plug_hole]
  intro Y hXY V _ hCtx
  rw [supportsCtx_iff] at hCtx
  refine hCtx Set.Subset.rfl (.acomma (tokenBunch k) U) ?_
  have hBY : bunchedFlixBase ⊆ Y := hBX.trans hXY
  have hUY : SupportsBunch Y U (.leaf (.atom .m)) := by
    rw [supportsBunch_leaf_iff, supportsFormula_atom_iff]
    exact BaseDerives.mono_base hXY hU
  have ha : SupportsFormula Y (.acomma (tokenBunch k) U) (.atom .a) := by
    simpa using bunchedFlix_member_supports_a k hBY U hUY
  have hc : SupportsFormula Y (.acomma (tokenBunch k) U) (.atom .c) := by
    simpa using bunchedFlix_member_supports_c hk hBY U hUY
  exact ⟨.acomma (tokenBunch k) U, .acomma (tokenBunch k) U, BunchExt.rfl, BunchExt.rfl, ha, hc⟩

/-- Any non-member with at least `3` tokens has the right to watch film `a`. -/
theorem bunchedFlix_nonmember_supports_a {k : ℕ} (hk : 3 ≤ k) :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole) .aunit (.atom .a) := by
  intro X hBX U _
  rw [supportsFormula_atom_iff, CtxBunch.plug_acommaRight, CtxBunch.plug_hole]
  exact BaseDerives.weak_acomma U (BaseDerives.of_axiom (hBX (mem_bunchedFlixBase_tokens_a hk)))

/-- Member Alice with `4` tokens can watch film `a`. -/
theorem alice_member_supports_a :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch 4) .hole)
      (.leaf (.atom .m)) (.atom .a) :=
  bunchedFlix_member_supports_a 4

/-- Member Alice with `4` tokens can watch film `b`. -/
theorem alice_member_supports_b :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch 4) .hole)
      (.leaf (.atom .m)) (.atom .b) :=
  bunchedFlix_member_supports_b 4

/-- Member Alice with `4` tokens can watch film `c`. -/
theorem alice_member_supports_c :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch 4) .hole)
      (.leaf (.atom .m)) (.atom .c) :=
  bunchedFlix_member_supports_c (by omega)

/-- Member Alice with `4` tokens supports `a ∧ c` (she can choose either film `a` or `c`). -/
theorem alice_member_supports_a_and_c :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch 4) .hole)
      (.leaf (.atom .m)) (.and (.atom .a) (.atom .c)) :=
  bunchedFlix_member_supports_a_and_c (by omega)

/-- Non-member Alice with `4` tokens can watch film `a`. -/
theorem alice_nonmember_supports_a :
    SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch 4) .hole) .aunit (.atom .a) :=
  bunchedFlix_nonmember_supports_a (by omega)

/-! ### Semantic Interpretation in `Set (ℕ × ℕ)` and Base Soundness -/

/-- Pointwise resource addition on `Set (ℕ × ℕ)`, tracking token counts in the first coordinate
and membership flags in the second coordinate. -/
def setAdd (A B : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = (x.1 + y.1, x.2 + y.2)}

/-- Membership characterization for `setAdd`. -/
@[simp]
theorem mem_setAdd {A B : Set (ℕ × ℕ)} {z : ℕ × ℕ} :
    z ∈ setAdd A B ↔ ∃ x ∈ A, ∃ y ∈ B, z = (x.1 + y.1, x.2 + y.2) :=
  Iff.rfl

/-- `setAdd` is monotone in both arguments. -/
theorem setAdd_mono {A₁ A₂ B₁ B₂ : Set (ℕ × ℕ)} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setAdd A₁ B₁ ⊆ setAdd A₂ B₂ := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hA hx, y, hB hy, rfl⟩

/-- `setAdd` is commutative. -/
theorem setAdd_comm (A B : Set (ℕ × ℕ)) : setAdd A B = setAdd B A := by
  ext z
  constructor <;>
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _)⟩

/-- `setAdd` is associative. -/
theorem setAdd_assoc (A B C : Set (ℕ × ℕ)) :
    setAdd (setAdd A B) C = setAdd A (setAdd B C) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, u, hu, rfl⟩
    exact ⟨x, hx, _, ⟨y, hy, u, hu, rfl⟩,
      Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)⟩
  · rintro ⟨x, hx, _, ⟨y, hy, u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, u, hu,
      Prod.ext (Nat.add_assoc _ _ _).symm (Nat.add_assoc _ _ _).symm⟩

/-- `{(0, 0)}` is a right unit for `setAdd`. -/
theorem setAdd_munit (A : Set (ℕ × ℕ)) : setAdd A {(0, 0)} = A := by
  ext z
  constructor
  · rintro ⟨x, hx, _, rfl, rfl⟩; simpa using hx
  · exact fun hz => ⟨z, hz, (0, 0), rfl, rfl⟩

/-- Resource-tracking valuation of `BunchedFlixAtom` in `Set (ℕ × ℕ)`, where pairs `(k, mem)`
record `k` tokens and membership count `mem`. -/
def bunchedFlixVal : BunchedFlixAtom → Set (ℕ × ℕ)
  | .m => {z | 1 ≤ z.2}
  | .p => {z | 1 ≤ z.1}
  | .a => {z | 1 ≤ z.2 ∨ 3 ≤ z.1}
  | .b => {z | 1 ≤ z.2}
  | .c => {z | 1 ≤ z.2 ∧ 2 ≤ z.1}
  | .other 0 => setAdd {z | 1 ≤ z.2 ∨ 3 ≤ z.1} {z | 1 ≤ z.2 ∧ 2 ≤ z.1}
  | .other (_ + 1) => ∅

/-- `bunchedFlixVal (.other 0)` equals `setAdd (bunchedFlixVal .a) (bunchedFlixVal .c)`. -/
theorem bunchedFlixVal_other_zero :
    bunchedFlixVal (.other 0) = setAdd (bunchedFlixVal .a) (bunchedFlixVal .c) :=
  rfl

/-- Denotation of atomic bunches in `Set (ℕ × ℕ)`, interpreting `,` via `setAdd` and `;` via
intersection. -/
def denote : Bunch BunchedFlixAtom → Set (ℕ × ℕ)
  | .leaf x => bunchedFlixVal x
  | .aunit => Set.univ
  | .munit => {(0, 0)}
  | .acomma S T => denote S ∩ denote T
  | .mcomma S T => setAdd (denote S) (denote T)

/-- Denotation of an atomic leaf is its valuation. -/
@[simp] theorem denote_leaf (x : BunchedFlixAtom) : denote (.leaf x) = bunchedFlixVal x := rfl

/-- Denotation of the additive unit is `Set.univ`. -/
@[simp] theorem denote_aunit : denote .aunit = Set.univ := rfl

/-- Denotation of the multiplicative unit is `{(0, 0)}`. -/
@[simp] theorem denote_munit : denote .munit = {(0, 0)} := rfl

/-- Denotation of an additive comma is set intersection. -/
@[simp] theorem denote_acomma (S T : Bunch BunchedFlixAtom) :
    denote (.acomma S T) = denote S ∩ denote T := rfl

/-- Denotation of a multiplicative comma is pointwise set addition `setAdd`. -/
@[simp] theorem denote_mcomma (S T : Bunch BunchedFlixAtom) :
    denote (.mcomma S T) = setAdd (denote S) (denote T) := rfl

/-- `denote` is monotone under contextual bunch plugging. -/
theorem denote_plug_mono (C : CtxBunch BunchedFlixAtom) {Q Q' : Bunch BunchedFlixAtom}
    (hQ : denote Q ⊆ denote Q') : denote (C.plug Q) ⊆ denote (C.plug Q') := by
  induction C with
  | hole => exact hQ
  | acommaLeft _ Θ ih => exact Set.inter_subset_inter_left (denote Θ) ih
  | acommaRight Γ _ ih => exact Set.inter_subset_inter_right (denote Γ) ih
  | mcommaLeft _ _ ih => exact setAdd_mono ih Set.Subset.rfl
  | mcommaRight _ _ ih => exact setAdd_mono Set.Subset.rfl ih

/-- Coherently equivalent bunches have identical denotations in `Set (ℕ × ℕ)`. -/
theorem denote_of_bunchEquiv {Q Q' : Bunch BunchedFlixAtom} (hEq : Q ≡ Q') :
    denote Q = denote Q' := by
  induction hEq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | acomma_assoc _ _ _ => simp only [denote_acomma, Set.inter_assoc]
  | acomma_comm _ _ => simp only [denote_acomma, Set.inter_comm]
  | acomma_aunit _ => simp only [denote_acomma, denote_aunit, Set.inter_univ]
  | mcomma_assoc _ _ _ => simp only [denote_mcomma, setAdd_assoc]
  | mcomma_comm _ _ => simp only [denote_mcomma, setAdd_comm]
  | mcomma_munit _ => simp only [denote_mcomma, denote_munit, setAdd_munit]
  | cong C _ ih =>
    exact Set.Subset.antisymm (denote_plug_mono C ih.subset) (denote_plug_mono C ih.symm.subset)

/-- Every resource pair in `denote (tokenBunch k)` carries at least `k` tokens. -/
theorem denote_tokenBunch_fst_ge :
    ∀ {k j mem : ℕ}, (j, mem) ∈ denote (tokenBunch k) → k ≤ j
  | 0, _, _, _ => Nat.zero_le _
  | 1, _, _, h => by simpa [tokenBunch_one, bunchedFlixVal] using h
  | n + 2, j, _, h => by
    rcases h with ⟨x, hx, y, hy, heq⟩
    have hx' : n + 1 ≤ x.1 := denote_tokenBunch_fst_ge (k := n + 1) (by simpa using hx)
    have hy' : 1 ≤ y.1 := by simpa [bunchedFlixVal] using hy
    have hfst : j = x.1 + y.1 := congrArg Prod.fst heq
    omega

/-- The resource pair `(k, 0)` belongs to `denote (tokenBunch k)` for every `k`. -/
theorem mem_denote_tokenBunch_zero : ∀ (k : ℕ), (k, 0) ∈ denote (tokenBunch k)
  | 0 => by simp
  | 1 => by simp [bunchedFlixVal]
  | n + 2 => by
    simp only [tokenBunch_succ_succ, denote_mcomma, denote_leaf, mem_setAdd]
    exact ⟨(n + 1, 0), mem_denote_tokenBunch_zero (n + 1), (1, 0), by simp [bunchedFlixVal], rfl⟩

/-- For every `k ≥ 1` and any membership count `mem`, `(k, mem)` belongs to
`denote (tokenBunch k)`. -/
theorem mem_denote_tokenBunch_succ :
    ∀ (k mem : ℕ), (k + 1, mem) ∈ denote (tokenBunch (k + 1))
  | 0, mem => by simp [bunchedFlixVal]
  | n + 1, mem => by
    simp only [tokenBunch_succ_succ, denote_mcomma, denote_leaf, mem_setAdd]
    exact ⟨(n + 1, mem), mem_denote_tokenBunch_succ n mem, (1, 0), by simp [bunchedFlixVal], rfl⟩

/-- Extended base `B⁺` obtained from `bunchedFlixBase` by adding the axiom `(a , c ▷ other 0)`,
testing simultaneous availability of films `a` and `c`. -/
def bunchedFlixBasePlus : Base BunchedFlixAtom :=
  insert (AtRule.ofList [] ⟨.mcomma (.leaf .a) (.leaf .c), .other 0⟩) bunchedFlixBase

/-- Every rule in `bunchedFlixBasePlus` is an axiom whose conclusion antecedent denotation is
contained in its goal atom's valuation. -/
theorem bunchedFlixBasePlus_rule_sound {r : AtRule BunchedFlixAtom}
    (hr : r ∈ bunchedFlixBasePlus) :
    r.premises = ∅ ∧ denote r.conclusion.ctx ⊆ bunchedFlixVal r.conclusion.goal := by
  rw [bunchedFlixBasePlus, Set.mem_insert_iff] at hr
  rcases hr with rfl | hrBase
  · exact ⟨AtRule.ofList_nil_premises _, by simp [bunchedFlixVal_other_zero]⟩
  · rcases hrBase with rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · exact ⟨AtRule.ofList_nil_premises _, fun _ hz => Or.inl hz⟩
    · exact ⟨AtRule.ofList_nil_premises _,
        fun ⟨_, _⟩ hz => Or.inr (hk.trans (denote_tokenBunch_fst_ge hz))⟩
    · exact ⟨AtRule.ofList_nil_premises _, Set.Subset.rfl⟩
    · refine ⟨AtRule.ofList_nil_premises _, fun ⟨_, _⟩ ⟨hzm, hzk⟩ => ?_⟩
      exact ⟨by simpa [bunchedFlixVal] using hzm, hk.trans (denote_tokenBunch_fst_ge hzk)⟩

/-- Soundness of `BaseDerives bunchedFlixBasePlus` with respect to `denote` and `bunchedFlixVal`. -/
theorem denote_subset_of_baseDerives_plus {S : Bunch BunchedFlixAtom} {x : BunchedFlixAtom}
    (hDer : BaseDerives bunchedFlixBasePlus S x) : denote S ⊆ bunchedFlixVal x := by
  induction hDer with
  | taut _ => exact Set.Subset.rfl
  | initial hr _ => exact (bunchedFlixBasePlus_rule_sound hr).2
  | rule hr _ _ => exact (bunchedFlixBasePlus_rule_sound hr).2
  | weak C _ _ ih => exact Set.Subset.trans (denote_plug_mono C (by simp)) ih
  | cont C _ ih => exact Set.Subset.trans (denote_plug_mono C (by simp)) ih
  | exch C _ hEq ih =>
    exact Set.Subset.trans (denote_plug_mono C (denote_of_bunchEquiv hEq).symm.subset) ih
  | cut C _ _ ih₁ ih₂ =>
    refine Set.Subset.trans (denote_plug_mono C ?_) ih₂
    exact ih₁

/-- Specialization of soundness in `B⁺` to the resource pair `(4, 1)` (four tokens and
membership). -/
theorem baseDerives_plus_preserves_four_one {S : Bunch BunchedFlixAtom} {x : BunchedFlixAtom}
    (hDer : BaseDerives bunchedFlixBasePlus S x) :
    (4, 1) ∈ denote S → (4, 1) ∈ bunchedFlixVal x :=
  fun hS => denote_subset_of_baseDerives_plus hDer hS

/-! ### Negative Access-Control Judgments -/

/-- With at most `4` tokens and a single membership, `(k, 1)` cannot belong to
`bunchedFlixVal (.other 0) = setAdd (bunchedFlixVal .a) (bunchedFlixVal .c)`. -/
theorem not_mem_bunchedFlixVal_other_zero {k : ℕ} (hk : k ≤ 4) :
    (k, 1) ∉ bunchedFlixVal (.other 0) := by
  rw [bunchedFlixVal_other_zero, mem_setAdd]
  rintro ⟨⟨k₁, mem₁⟩, ha, ⟨k₂, mem₂⟩, ⟨hm₂, hk₂⟩, heq⟩
  have ⟨hfst, hsnd⟩ := Prod.ext_iff.mp heq
  rcases ha with hm₁ | hk₁ <;> omega

/-- In `bunchedFlixBasePlus`, the multiplicative bunch `a , c` supports `other 0`. -/
theorem bunchedFlixBasePlus_supportsCtx_other_zero :
    SupportsCtx bunchedFlixBasePlus .hole
      (.mcomma (.leaf (.atom .a)) (.leaf (.atom .c))) (.atom (.other 0)) := by
  intro Y hBY T hT
  rw [supportsBunch_mcomma_iff] at hT
  rcases hT with ⟨Q₁, Q₂, hExt, hQ₁, hQ₂⟩
  rw [supportsBunch_leaf_iff, supportsFormula_atom_iff] at hQ₁ hQ₂
  rw [supportsFormula_atom_iff, CtxBunch.plug_hole]
  have hAx : BaseDerives Y (.mcomma (.leaf .a) (.leaf .c)) (.other 0) :=
    BaseDerives.of_axiom (hBY (Set.mem_insert _ _))
  have hStep₁ := BaseDerives.cut (.mcommaLeft .hole (.leaf BunchedFlixAtom.c)) hQ₁ hAx
  exact BaseDerives.mono_bunchExt hExt (BaseDerives.cut (.mcommaRight Q₁ .hole) hQ₂ hStep₁)

/-- A member with `1 ≤ k ≤ 4` tokens cannot watch both `a` and `c` simultaneously (`a * c`). -/
theorem bunchedFlix_member_not_supports_a_mand_c {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ¬ SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole)
        (.leaf (.atom .m)) (.mand (.atom .a) (.atom .c)) := by
  intro hSupp
  have hBP : bunchedFlixBase ⊆ bunchedFlixBasePlus := Set.subset_insert _ _
  have hm : SupportsBunch bunchedFlixBasePlus (.leaf .m) (.leaf (.atom .m)) := by
    rw [supportsBunch_leaf_iff, supportsFormula_atom_iff]
    exact BaseDerives.taut BunchedFlixAtom.m
  have hMand := hSupp hBP (.leaf .m) hm
  rw [supportsFormula_mand_iff, CtxBunch.plug_acommaRight, CtxBunch.plug_hole] at hMand
  have hDer : BaseDerives bunchedFlixBasePlus (.acomma (tokenBunch k) (.leaf .m)) (.other 0) := by
    simpa [supportsFormula_atom_iff] using
      hMand Set.Subset.rfl .hole (.other 0) bunchedFlixBasePlus_supportsCtx_other_zero
  have hDen : (k, 1) ∈ denote (.acomma (tokenBunch k) (.leaf .m)) := by
    rw [denote_acomma, Set.mem_inter_iff]
    refine ⟨?_, by simp [bunchedFlixVal]⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    exact mem_denote_tokenBunch_succ k' 1
  exact not_mem_bunchedFlixVal_other_zero hk4 (denote_subset_of_baseDerives_plus hDer hDen)

/-- Member Alice with `4` tokens cannot access `a * c` (watching both films simultaneously). -/
theorem alice_member_not_supports_a_mand_c :
    ¬ SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch 4) .hole)
        (.leaf (.atom .m)) (.mand (.atom .a) (.atom .c)) :=
  bunchedFlix_member_not_supports_a_mand_c (by omega) (by omega)

/-- A non-member with `k` tokens cannot derive an atom `x` when `(k, 0) ∉ bunchedFlixVal x`. -/
theorem bunchedFlix_nonmember_not_supports_atom {k : ℕ} {x : BunchedFlixAtom}
    (hx : (k, 0) ∉ bunchedFlixVal x) :
    ¬ SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole) .aunit (.atom x) := by
  intro hSupp
  have hDer : BaseDerives bunchedFlixBase (.acomma (tokenBunch k) .aunit) x := by
    simpa [supportsFormula_atom_iff] using hSupp Set.Subset.rfl .aunit trivial
  have hDerPlus : BaseDerives bunchedFlixBasePlus (.acomma (tokenBunch k) .aunit) x :=
    BaseDerives.mono_base (Set.subset_insert _ _) hDer
  have hDen : (k, 0) ∈ denote (.acomma (tokenBunch k) .aunit) :=
    ⟨mem_denote_tokenBunch_zero k, Set.mem_univ _⟩
  exact hx (denote_subset_of_baseDerives_plus hDerPlus hDen)

/-- No non-member with `k` tokens has the right to watch film `b`. -/
theorem bunchedFlix_nonmember_not_supports_b (k : ℕ) :
    ¬ SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole) .aunit (.atom .b) :=
  bunchedFlix_nonmember_not_supports_atom (fun (hb : 1 ≤ (0 : ℕ)) => by omega)

/-- No non-member with `k` tokens has the right to watch film `c`. -/
theorem bunchedFlix_nonmember_not_supports_c (k : ℕ) :
    ¬ SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole) .aunit (.atom .c) :=
  bunchedFlix_nonmember_not_supports_atom (fun (hc : 1 ≤ (0 : ℕ) ∧ 2 ≤ k) => by omega)

/-- A non-member with at most `2` tokens does not have the right to watch film `a`. -/
theorem bunchedFlix_nonmember_not_supports_a {k : ℕ} (hk : k ≤ 2) :
    ¬ SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch k) .hole) .aunit (.atom .a) :=
  bunchedFlix_nonmember_not_supports_atom (fun (ha : 1 ≤ (0 : ℕ) ∨ 3 ≤ k) => by omega)

/-- Non-member Alice with `4` tokens cannot watch film `b`. -/
theorem alice_nonmember_not_supports_b :
    ¬ SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch 4) .hole) .aunit (.atom .b) :=
  bunchedFlix_nonmember_not_supports_b 4

/-- Non-member Alice with `4` tokens cannot watch film `c`. -/
theorem alice_nonmember_not_supports_c :
    ¬ SupportsCtx bunchedFlixBase (.acommaRight (tokenBunch 4) .hole) .aunit (.atom .c) :=
  bunchedFlix_nonmember_not_supports_c 4

end Papers.arxiv_2311_16719
