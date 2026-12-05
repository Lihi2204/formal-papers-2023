module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.GameRuns

/-!
# Evaluation Game Ordinal Signatures, Augmented Environments, and Step Preservation

Formalization of lexicographic ordinal signature vectors, prefix well-ordering, signature-indexed
augmented valuations, position satisfaction, minimal witness signatures, and non-fixed-point step
preservation supporting Theorem 8 in Section 3 of
Leonardo Pacheco's "Game semantics for the constructive $\mu$-calculus" (`arXiv:2308.16697v1`).

## Main declarations

- `Sig`, `sigLt`, `sigLe`, `sigPrefixLt`, `sigPrefixLe`, `sigLt_wf`, `sigPrefixLt_wf`,
  `sigLt_trichotomous`, `sigPrefixLt_trans_le`, `sigPrefixLe_trans_lt`, `sigPrefixLe_trans`:
  lexicographic ordinal signatures and prefix well-foundedness.
- `wantsTrue`, `stabOrd`, `stabSig`, `envPrefix`, `envSig`, `fullEnv`, `envPrefix_stab_eq_full`,
  `fullEnv_eq_dual`, `gameTruthSet_envSig_eq_init`, `gameTruthSet_envSig_fixOp`,
  `gameTruthSet_envSig_body`, `envSig_get_var`: augmented valuation environments mapping opponent
  fixed points to ordinal approximants and target fixed points to stabilized fixed points.
- `posHolds`, `posOk`, `posHolds_of_fallible`, `posOk_of_fallible`,
  `owner_eq_dual_of_posOk_terminal`, `sigOf`, `posOk_sigOf`, `sigOf_le_of_posOk`,
  `nonFix_preserve_step`: position satisfaction, minimal witness signatures, terminal-owner
  property, and non-fixed-point step preservation.

## Source correspondence

- `mu-game-semantics.tex`:
  - Ordinal signatures, lexicographic prefix order, augmented models $M_i$, $M_i^r$, minimal
    signatures, and non-fixed-point step preservation in the proof of Theorem 8
    (`\label{thm::corectness-game-semantics}`, L598–754): `Sig`, `sigLt`, `sigPrefixLt`,
    `envPrefix`, `envSig`, `fullEnv`, `posOk`, `sigOf`, `nonFix_preserve_step`.

## Formalization Notes

- The signature proof of Theorem 8 (`\label{thm::corectness-game-semantics}`, L607–715,
  L727–754) assigns ordinal approximants to fixed points owned by the winning player instead of the
  opponent; `envPrefix` assigns ordinal approximants to the opponent's fixed points (`target.dual`)
  and full fixed points to `target`, ensuring infinite regenerations contradict well-foundedness of
  `sigPrefixLt`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Ordinal Signatures and Augmented Valuation Environments -/

section Signatures

/-- Length-`n` ordinal signature vector tracking opponent fixed-point approximants. -/
abbrev Sig (n : ℕ) : Type (w + 1) := Fin n → Ordinal.{w}

/-- Strict lexicographic order on `Sig n`. -/
def sigLt {n : ℕ} (r₁ r₂ : Sig.{w} n) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → r₁ j = r₂ j) ∧ r₁ i < r₂ i

/-- Non-strict lexicographic order on `Sig n`. -/
def sigLe {n : ℕ} (r₁ r₂ : Sig.{w} n) : Prop :=
  sigLt r₁ r₂ ∨ r₁ = r₂

/-- Strict lexicographic order on the prefix `0..k` of `Sig n`. -/
def sigPrefixLt {n : ℕ} (k : ℕ) (r₁ r₂ : Sig.{w} n) : Prop :=
  ∃ i : Fin n, i.1 ≤ k ∧ (∀ j : Fin n, j < i → r₁ j = r₂ j) ∧ r₁ i < r₂ i

/-- Non-strict lexicographic order on the prefix `0..k` of `Sig n`. -/
def sigPrefixLe {n : ℕ} (k : ℕ) (r₁ r₂ : Sig.{w} n) : Prop :=
  sigPrefixLt k r₁ r₂ ∨ ∀ j : Fin n, j.1 ≤ k → r₁ j = r₂ j

private def splitSig {n : ℕ} (r : Sig.{w} (n + 1)) : Ordinal.{w} × Sig.{w} n :=
  (r 0, fun j : Fin n ↦ r j.succ)

lemma sigLt_wf (n : ℕ) : WellFounded (sigLt.{w} (n := n)) := by
  induction n with
  | zero => exact ⟨fun _ ↦ Acc.intro _ fun _ ⟨i, _⟩ ↦ Fin.elim0 i⟩
  | succ m ih =>
      refine Subrelation.wf
        (r := InvImage (Prod.Lex (· < ·) (sigLt.{w} (n := m))) splitSig) ?_
        (InvImage.wf splitSig (WellFounded.prod_lex Ordinal.lt_wf ih))
      rintro r₁ r₂ ⟨i, heq, hlt⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · exact Prod.Lex.left _ _ hlt
      · have h0 : r₁ 0 = r₂ 0 := heq 0 (Fin.mk_lt_mk.2 (Nat.zero_lt_succ k.1))
        change Prod.Lex (· < ·) (sigLt.{w} (n := m)) (r₁ 0, fun j ↦ r₁ j.succ)
          (r₂ 0, fun j ↦ r₂ j.succ)
        rw [h0]
        exact Prod.Lex.right _ ⟨k, fun j hj ↦ heq j.succ (Fin.succ_lt_succ_iff.2 hj), hlt⟩

lemma sigPrefixLt_wf {n : ℕ} (k : ℕ) : WellFounded (sigPrefixLt.{w} (n := n) k) := by
  by_cases hkn : k < n
  · let restr : Sig.{w} n → Sig.{w} (k + 1) := fun r j ↦ r ⟨j.1, by omega⟩
    refine Subrelation.wf (r := InvImage (sigLt.{w} (n := k + 1)) restr) ?_
      (InvImage.wf restr (sigLt_wf.{w} (k + 1)))
    rintro r₁ r₂ ⟨i, hik, heq, hlt⟩
    refine ⟨⟨i.1, Nat.lt_succ_of_le hik⟩, fun j hj ↦ ?_, hlt⟩
    exact heq ⟨j.1, by omega⟩ (Fin.mk_lt_mk.1 hj)
  · refine Subrelation.wf (r := sigLt.{w} (n := n)) ?_ (sigLt_wf.{w} n)
    rintro r₁ r₂ ⟨i, _, heq, hlt⟩
    exact ⟨i, heq, hlt⟩

lemma sigLt_irrefl {n : ℕ} (r : Sig.{w} n) : ¬ sigLt r r := by
  rintro ⟨i, _, hlt⟩; exact lt_irrefl (r i) hlt

lemma sigLt_trichotomous {n : ℕ} (r₁ r₂ : Sig.{w} n) :
    sigLt r₁ r₂ ∨ r₁ = r₂ ∨ sigLt r₂ r₁ := by
  classical
  by_cases heq : r₁ = r₂
  · exact Or.inr (Or.inl heq)
  · have hne : ∃ k : ℕ, ∃ hk : k < n, r₁ ⟨k, hk⟩ ≠ r₂ ⟨k, hk⟩ := by
      by_contra hall; apply heq; ext i; by_contra h; exact hall ⟨i.1, i.2, h⟩
    let k₀ := Nat.find hne
    have hk₀ := Nat.find_spec hne
    let i₀ : Fin n := ⟨k₀, hk₀.1⟩
    have hlt_eq : ∀ j : Fin n, j < i₀ → r₁ j = r₂ j := fun j hj ↦ by
      by_contra hne'
      exact Nat.find_min hne (Fin.mk_lt_mk.1 hj) ⟨j.2, hne'⟩
    rcases lt_trichotomy (r₁ i₀) (r₂ i₀) with h | h | h
    · exact Or.inl ⟨i₀, hlt_eq, h⟩
    · exact absurd h hk₀.2
    · exact Or.inr (Or.inr ⟨i₀, fun j hj ↦ (hlt_eq j hj).symm, h⟩)

lemma sigLt_not_lt_imp_le {n : ℕ} {r₁ r₂ : Sig.{w} n} (h : ¬ sigLt r₂ r₁) :
    sigLe r₁ r₂ := by
  rcases sigLt_trichotomous r₁ r₂ with h12 | rfl | h21
  · exact Or.inl h12
  · exact Or.inr rfl
  · exact absurd h21 h

lemma sigLe_imp_prefixLe {n : ℕ} (k : ℕ) {r₁ r₂ : Sig.{w} n} (h : sigLe r₁ r₂) :
    sigPrefixLe k r₁ r₂ := by
  rcases h with ⟨i, heq, hlt⟩ | rfl
  · by_cases hik : i.1 ≤ k
    · exact Or.inl ⟨i, hik, heq, hlt⟩
    · exact Or.inr fun j hj ↦ heq j (Fin.mk_lt_mk.2 (by omega))
  · exact Or.inr fun _ _ ↦ rfl

lemma sigPrefixLt_trans_le {n : ℕ} {k : ℕ} {r₁ r₂ r₃ : Sig.{w} n}
    (h₁ : sigPrefixLt k r₁ r₂) (h₂ : sigPrefixLe k r₂ r₃) : sigPrefixLt k r₁ r₃ := by
  rcases h₁ with ⟨i₁, hi₁k, heq₁, hlt₁⟩
  rcases h₂ with ⟨i₂, hi₂k, heq₂, hlt₂⟩ | heq₂
  · rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
    · exact ⟨i₁, hi₁k, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (lt_trans hj h12)),
        by rw [← heq₂ i₁ h12]; exact hlt₁⟩
    · exact ⟨i₁, hi₁k, fun j hj ↦ (heq₁ j hj).trans (heq₂ j hj), lt_trans hlt₁ hlt₂⟩
    · exact ⟨i₂, hi₂k, fun j hj ↦ (heq₁ j (lt_trans hj h21)).trans (heq₂ j hj),
        by rw [heq₁ i₂ h21]; exact hlt₂⟩
  · refine ⟨i₁, hi₁k, fun j hj ↦ (heq₁ j hj).trans (heq₂ j ?_), ?_⟩
    · have : j.1 < i₁.1 := hj; omega
    · rw [← heq₂ i₁ hi₁k]; exact hlt₁

lemma sigPrefixLe_trans_lt {n : ℕ} {k : ℕ} {r₁ r₂ r₃ : Sig.{w} n}
    (h₁ : sigPrefixLe k r₁ r₂) (h₂ : sigPrefixLt k r₂ r₃) : sigPrefixLt k r₁ r₃ := by
  rcases h₁ with ⟨i₁, hi₁k, heq₁, hlt₁⟩ | heq₁
  · exact sigPrefixLt_trans_le ⟨i₁, hi₁k, heq₁, hlt₁⟩ (Or.inl h₂)
  · rcases h₂ with ⟨i₂, hi₂k, heq₂, hlt₂⟩
    refine ⟨i₂, hi₂k, fun j hj ↦ (heq₁ j ?_).trans (heq₂ j hj), ?_⟩
    · have : j.1 < i₂.1 := hj; omega
    · rw [heq₁ i₂ hi₂k]; exact hlt₂

lemma sigPrefixLe_trans {n : ℕ} {k : ℕ} {r₁ r₂ r₃ : Sig.{w} n}
    (h₁ : sigPrefixLe k r₁ r₂) (h₂ : sigPrefixLe k r₂ r₃) : sigPrefixLe k r₁ r₃ := by
  rcases h₂ with hlt₂ | heq₂
  · exact Or.inl (sigPrefixLe_trans_lt h₁ hlt₂)
  · rcases h₁ with hlt₁ | heq₁
    · exact Or.inl (sigPrefixLt_trans_le hlt₁ (Or.inr heq₂))
    · exact Or.inr fun j hj ↦ (heq₁ j hj).trans (heq₂ j hj)

end Signatures

/-! ### Augmented Valuation Environments `envPrefix` and Signature Invariance -/

/-- Whether winning target player `target` wants `posHolds` to be `true` at role `r`. -/
def wantsTrue (target : Player) (r : Role) : Bool :=
  (target == .P1 && r == .verifier) || (target == .P2 && r == .refuter)

lemma wantsTrue_dual_role (target : Player) (r : Role) :
    wantsTrue target r.dual = !wantsTrue target r := by
  cases target <;> cases r <;> rfl

lemma playerOf_eq_target_iff (target : Player) (r owner : Role) :
    Role.playerOf r owner = target ↔
      (wantsTrue target r = true ∧ owner = .verifier) ∨
      (wantsTrue target r = false ∧ owner = .refuter) := by
  cases target <;> cases r <;> cases owner <;> simp [wantsTrue]

lemma fixOwner_eq_dual_iff {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (φ : Formula P V) (target : Player) (op : FixOp) (x : V) (body : Formula P V) :
    fixOwner φ op x body = target.dual ↔
      (wantsTrue target (fixReachRole φ op x body) = true ∧ op = .mu) ∨
      (wantsTrue target (fixReachRole φ op x body) = false ∧ op = .nu) := by
  rw [fixOwner_def, fixOwnedByP1_def]
  cases target <;> cases op <;> cases fixReachRole φ _ x body <;> simp [wantsTrue]

/-- Stabilizing Hartogs ordinal for subsets of `M.W`. -/
noncomputable def stabOrd {P : Type u} (M : CKModel.{u, w} P) : Ordinal.{w} :=
  Cardinal.ord (Order.succ (Cardinal.mk (Set M.W)))

/-- Constant stabilizing signature assigning `stabOrd M` to every fixed-point binder. -/
noncomputable def stabSig {P : Type u} (M : CKModel.{u, w} P) (n : ℕ) : Sig.{w} n :=
  fun _ ↦ stabOrd M

/-- Prefix-`k` augmented valuation environment: assigns opponent fixed points their ordinal
approximant at `r[k]` and target fixed points their full fixed point. -/
noncomputable def envPrefix {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (M : CKModel.{u, w} P) (env : V → Set M.W) (φ : Formula P V)
    (target : Player) (r : Sig.{w} (fixOpsList φ).length) : ℕ → V → Set M.W
  | 0 => env
  | k + 1 =>
      if hk : k < (fixOpsList φ).length then
        let p := (fixOpsList φ)[k]
        let cur := envPrefix M env φ target r k
        let F : Set M.W → Set M.W :=
          fun A ↦ M.fallible ∪ gameTruthSet M (Function.update cur p.2.1 A) p.2.2
        let val : Set M.W :=
          if fixOwner φ p.1 p.2.1 p.2.2 = target.dual then
            match p.1 with
            | .mu => lfpApprox F (r ⟨k, hk⟩)
            | .nu => gfpApprox F (r ⟨k, hk⟩)
          else
            match p.1 with
            | .mu => Order.lfp F
            | .nu => Order.gfp F
        Function.update cur p.2.1 val
      else envPrefix M env φ target r k

/-- Full augmented valuation environment determined by signature `r`. -/
noncomputable def envSig {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (M : CKModel.{u, w} P) (env : V → Set M.W) (φ : Formula P V)
    (target : Player) (r : Sig.{w} (fixOpsList φ).length) : V → Set M.W :=
  envPrefix M env φ target r (fixOpsList φ).length

/-- Stabilized augmented valuation environment assigning every fixed-point binder its full fixed
point. -/
noncomputable def fullEnv {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (M : CKModel.{u, w} P) (env : V → Set M.W) (φ : Formula P V)
    (target : Player) : V → Set M.W :=
  envSig M env φ target (stabSig M (fixOpsList φ).length)

section EnvPrefixLemmas

variable {P : Type u} {V : Type v}

lemma sigPrefixLt_iff {n : ℕ} (k : ℕ) (r₁ r₂ : Sig.{w} n) :
    sigPrefixLt k r₁ r₂ ↔
      ∃ i : Fin n, i.1 ≤ k ∧ (∀ j : Fin n, j < i → r₁ j = r₂ j) ∧ r₁ i < r₂ i := Iff.rfl

lemma sigPrefixLe_iff {n : ℕ} (k : ℕ) (r₁ r₂ : Sig.{w} n) :
    sigPrefixLe k r₁ r₂ ↔
      sigPrefixLt k r₁ r₂ ∨ ∀ j : Fin n, j.1 ≤ k → r₁ j = r₂ j := Iff.rfl

lemma fullEnv_def [DecidableEq P] [DecidableEq V] (M : CKModel.{u, w} P) (env : V → Set M.W)
    (φ : Formula P V) (target : Player) :
    fullEnv M env φ target = envSig M env φ target (stabSig M (fixOpsList φ).length) := rfl

lemma envPrefix_succ_lt [DecidableEq P] [DecidableEq V] (M : CKModel.{u, w} P)
    (env : V → Set M.W) (φ : Formula P V) (target : Player) (r : Sig.{w} (fixOpsList φ).length)
    {k : ℕ} (hk : k < (fixOpsList φ).length) :
    let p := (fixOpsList φ)[k]
    let cur := envPrefix M env φ target r k
    let F : Set M.W → Set M.W :=
      fun A ↦ M.fallible ∪ gameTruthSet M (Function.update cur p.2.1 A) p.2.2
    envPrefix M env φ target r (k + 1) =
      Function.update cur p.2.1
        (if fixOwner φ p.1 p.2.1 p.2.2 = target.dual then
          match p.1 with
          | .mu => lfpApprox F (r ⟨k, hk⟩)
          | .nu => gfpApprox F (r ⟨k, hk⟩)
        else
          match p.1 with
          | .mu => Order.lfp F
          | .nu => Order.gfp F) := by
  simp only [envPrefix, hk, ↓reduceDIte]

lemma envPrefix_op_monotone [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) {k : ℕ} (hk : k < (fixOpsList φ).length) :
    Monotone (fun A ↦ M.fallible ∪
      gameTruthSet M (Function.update (envPrefix M env φ target r k)
        (fixOpsList φ)[k].2.1 A) (fixOpsList φ)[k].2.2) := by
  have hmem := (mem_fixOpsList_iff_mem_subformulas φ _ _ _).1 (List.getElem_mem hk)
  have hwf_sub := hwf.subformula hmem
  change (Formula.fixOp (fixOpsList φ)[k].1 (fixOpsList φ)[k].2.1
    (fixOpsList φ)[k].2.2).IsWf at hwf_sub
  have hpos : OccursPos (fixOpsList φ)[k].2.1 (fixOpsList φ)[k].2.2 := by
    cases hop : (fixOpsList φ)[k].1 <;> rw [hop] at hwf_sub
    · exact (by simpa using hwf_sub : OccursPos _ _ ∧ _).1
    · exact (by simpa using hwf_sub : OccursPos _ _ ∧ _).1
  exact gameTruthSet_op_monotone M _ hpos

lemma envPrefix_agree_lt [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) (φ : Formula P V) (target : Player)
    {r₁ r₂ : Sig.{w} (fixOpsList φ).length}
    {k : ℕ} (hagree : ∀ j : Fin (fixOpsList φ).length, j.1 < k → r₁ j = r₂ j) :
    envPrefix M env φ target r₁ k = envPrefix M env φ target r₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk_prev := ih (fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj))
      by_cases hk : k < (fixOpsList φ).length
      · simp only [envPrefix, hk, ↓reduceDIte, hk_prev, hagree ⟨k, hk⟩ (Nat.lt_succ_self k)]
      · simp only [envPrefix, hk, ↓reduceDIte, hk_prev]

lemma envPrefix_stab_eq_full [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (target : Player) (k : ℕ) :
    envPrefix M env φ target (stabSig M (fixOpsList φ).length) k =
      envPrefix M env φ target.dual (stabSig M (fixOpsList φ).length) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases hk : k < (fixOpsList φ).length
      · simp only [envPrefix, hk, ↓reduceDIte]
        have hmono : Monotone (fun A ↦ M.fallible ∪
            gameTruthSet M (Function.update
              (envPrefix M env φ target (stabSig M _) k)
              (fixOpsList φ)[k].2.1 A) (fixOpsList φ)[k].2.2) :=
          envPrefix_op_monotone env hwf target _ hk
        rw [ih]
        have hmono' : Monotone (fun A ↦ M.fallible ∪
            gameTruthSet M (Function.update
              (envPrefix M env φ target.dual (stabSig M _) k)
              (fixOpsList φ)[k].2.1 A) (fixOpsList φ)[k].2.2) := by
          simpa [ih] using hmono
        congr 1
        dsimp only [stabSig, stabOrd]
        cases target <;> split_ifs <;> cases h : (fixOpsList φ)[k].1 <;>
          first
          | rfl
          | exact lfpApprox_ord_eq_lfp hmono'
          | exact (lfpApprox_ord_eq_lfp hmono').symm
          | exact gfpApprox_ord_eq_gfp hmono'
          | exact (gfpApprox_ord_eq_gfp hmono').symm
      · simp only [envPrefix, hk, ↓reduceDIte, ih]

lemma fullEnv_eq_dual [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hwf : φ.IsWf) (target : Player) :
    fullEnv M env φ target = fullEnv M env φ target.dual :=
  envPrefix_stab_eq_full env hwf target (fixOpsList φ).length

lemma envPrefix_eq_of_not_free [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) (φ : Formula P V) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) {sub : Formula P V} {j k : ℕ} (hjk : j ≤ k)
    (hnf : ∀ m : ℕ, ∀ (hm : m < (fixOpsList φ).length), j ≤ m → m < k →
      (fixOpsList φ)[m].2.1 ∉ sub.freeVars) :
    gameTruthSet M (envPrefix M env φ target r k) sub =
      gameTruthSet M (envPrefix M env φ target r j) sub := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · rfl
      · have ih' := ih (Nat.le_of_lt_succ hlt) (fun m hm hjm hmk ↦
          hnf m hm hjm (Nat.lt_succ_of_lt hmk))
        rw [← ih']
        by_cases hk : k < (fixOpsList φ).length
        · simp only [envPrefix, hk, ↓reduceDIte]
          refine gameTruthSet_congr M sub fun x hx ↦ ?_
          have hne : x ≠ (fixOpsList φ)[k].2.1 := fun h ↦ by
            subst h; exact hnf k hk (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self k) hx
          simp [Function.update_of_ne hne]
        · simp only [envPrefix, hk, ↓reduceDIte]

private lemma fixOp_var_not_mem_freeVars_ge [DecidableEq V] {φ : Formula P V}
    (hu : φ.UniqueBinders) {k m : ℕ} (hk : k < (fixOpsList φ).length)
    (hm : m < (fixOpsList φ).length) (hkm : k ≤ m) :
    (fixOpsList φ)[m].2.1 ∉
      (Formula.fixOp (fixOpsList φ)[k].1 (fixOpsList φ)[k].2.1 (fixOpsList φ)[k].2.2).freeVars := by
  classical
  rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
  · cases h : (fixOpsList φ)[k].1 <;> simp
  · intro hxf
    set pk := (fixOpsList φ)[k]
    set pm := (fixOpsList φ)[m]
    have hmem_k : Formula.fixOp pk.1 pk.2.1 pk.2.2 ∈ φ.subformulas :=
      (mem_fixOpsList_iff_mem_subformulas φ _ _ _).1 (List.getElem_mem hk)
    have hmem_m : Formula.fixOp pm.1 pm.2.1 pm.2.2 ∈ φ.subformulas :=
      (mem_fixOpsList_iff_mem_subformulas φ _ _ _).1 (List.getElem_mem hm)
    have hxb : pm.2.1 ∈ φ.boundVars :=
      (Formula.mem_boundVars_iff_exists_fixOp φ _).2 ⟨pm.1, pm.2.2, hmem_m⟩
    obtain ⟨op', body', hfind', hsub'⟩ :=
      mem_subformulas_freeVars_bound_ancestor hu hmem_k hxf hxb
    have hmem' := fixOp_mem_subformulas_of_findFixOp? hfind'
    have ⟨hop, hbody⟩ := hu.eq_of_fixOp_mem_subformulas hmem' hmem_m
    have heq' : Formula.fixOp op' pm.2.1 body' = Formula.fixOp pm.1 pm.2.1 pm.2.2 := by
      rw [hop, hbody]
    have hsub'' : Formula.fixOp pk.1 pk.2.1 pk.2.2 ∈
        (Formula.fixOp pm.1 pm.2.1 pm.2.2).subformulas := by
      rw [← heq']; cases op' <;> exact Finset.mem_insert_of_mem hsub'
    exact fixOpsList_order hu hk hm hlt hsub''

private lemma fixOp_var_not_mem_freeVars_body_gt [DecidableEq V] {φ : Formula P V}
    (hu : φ.UniqueBinders) {k m : ℕ} (hk : k < (fixOpsList φ).length)
    (hm : m < (fixOpsList φ).length) (hkm : k < m) :
    (fixOpsList φ)[m].2.1 ∉ (fixOpsList φ)[k].2.2.freeVars := by
  classical
  intro hxf
  have hne : (fixOpsList φ)[m].2.1 ≠ (fixOpsList φ)[k].2.1 := by
    intro heq
    have hnd := hu.nodup
    rw [← fixOpsList_map_var] at hnd
    have : m = k := Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := ⟨m, by simp [hm]⟩) (a₂ := ⟨k, by simp [hk]⟩) (by simpa using heq))
    omega
  apply fixOp_var_not_mem_freeVars_ge hu hk hm hkm.le
  cases h : (fixOpsList φ)[k].1 <;> simp [hne, hxf]

lemma gameTruthSet_envSig_eq_init [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hu : φ.UniqueBinders) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) :
    gameTruthSet M (envSig M env φ target r) φ = gameTruthSet M env φ := by
  refine envPrefix_eq_of_not_free env φ target r (Nat.zero_le _) fun _m hm _ _ hx ↦ ?_
  have hmem := (mem_fixOpsList_iff_mem_subformulas φ _ _ _).1 (List.getElem_mem hm)
  have hxb : (fixOpsList φ)[_m].2.1 ∈ φ.boundVars :=
    (Formula.mem_boundVars_iff_exists_fixOp φ _).2 ⟨_, _, hmem⟩
  exact Finset.disjoint_left.1 hu.disjoint hxb hx

lemma gameTruthSet_envSig_fixOp [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hu : φ.UniqueBinders) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) {k : ℕ} (hk : k < (fixOpsList φ).length) :
    gameTruthSet M (envSig M env φ target r)
        (Formula.fixOp (fixOpsList φ)[k].1 (fixOpsList φ)[k].2.1 (fixOpsList φ)[k].2.2) =
      gameTruthSet M (envPrefix M env φ target r k)
        (Formula.fixOp (fixOpsList φ)[k].1 (fixOpsList φ)[k].2.1 (fixOpsList φ)[k].2.2) :=
  envPrefix_eq_of_not_free env φ target r hk.le fun _m hm hkm _ ↦
    fixOp_var_not_mem_freeVars_ge hu hk hm hkm

lemma gameTruthSet_envSig_body [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hu : φ.UniqueBinders) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) {k : ℕ} (hk : k < (fixOpsList φ).length) :
    gameTruthSet M (envSig M env φ target r) (fixOpsList φ)[k].2.2 =
      gameTruthSet M (envPrefix M env φ target r (k + 1)) (fixOpsList φ)[k].2.2 :=
  envPrefix_eq_of_not_free env φ target r hk fun _m hm hkm _ ↦
    fixOp_var_not_mem_freeVars_body_gt hu hk hm hkm

lemma envPrefix_later_var_eq [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hu : φ.UniqueBinders) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) {k j : ℕ} (hk : k < (fixOpsList φ).length)
    (hkj : k + 1 ≤ j) :
    envPrefix M env φ target r j (fixOpsList φ)[k].2.1 =
      envPrefix M env φ target r (k + 1) (fixOpsList φ)[k].2.1 := by
  induction j with
  | zero => omega
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le hkj with heq | hlt
      · rw [heq]
      · rw [← ih (Nat.le_of_lt_succ hlt)]
        by_cases hj : j < (fixOpsList φ).length
        · simp only [envPrefix, hj, ↓reduceDIte]
          have hne : (fixOpsList φ)[k].2.1 ≠ (fixOpsList φ)[j].2.1 := by
            intro heq
            have hnd := hu.nodup
            rw [← fixOpsList_map_var] at hnd
            have : k = j := Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hnd)
              (a₁ := ⟨k, by simp [hk]⟩) (a₂ := ⟨j, by simp [hj]⟩) (by simpa using heq))
            omega
          split_ifs <;> simp [Function.update_of_ne hne]
        · simp only [envPrefix, hj, ↓reduceDIte]

lemma envSig_get_var [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) {φ : Formula P V} (hu : φ.UniqueBinders) (target : Player)
    (r : Sig.{w} (fixOpsList φ).length) {k : ℕ} (hk : k < (fixOpsList φ).length) :
    envSig M env φ target r (fixOpsList φ)[k].2.1 =
      envPrefix M env φ target r (k + 1) (fixOpsList φ)[k].2.1 :=
  envPrefix_later_var_eq env hu target r hk hk

end EnvPrefixLemmas

/-! ### Position Satisfaction, Minimal Signatures, and Step Preservation -/

/-- Truth of a game position under valuation environment `e`. -/
def posHolds {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (e : V → Set M.W) : Position P V M.W → Prop
  | .main v ψ _ => v ∈ gameTruthSet M e ψ
  | .diaAux v ψ _ => v ∈ M.fallible ∨ ∃ u, (v, u) ∈ M.rel ∧ u ∈ gameTruthSet M e ψ
  | .boxAux v ψ _ => v ∈ M.fallible ∨ ∀ u, (v, u) ∈ M.rel → u ∈ gameTruthSet M e ψ
  | .impAux v ψ θ _ => v ∈ M.fallible ∨ (v ∈ gameTruthSet M e ψ → v ∈ gameTruthSet M e θ)

/-- Whether position `pos` favors `target` under valuation environment `e`. -/
def posOk {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (e : V → Set M.W) (target : Player) (pos : Position P V M.W) : Prop :=
  if wantsTrue target pos.role then posHolds M e pos else ¬ posHolds M e pos

section PositionLemmas

variable {P : Type u} {V : Type v}

@[simp] lemma posOk_main [DecidableEq V] {M : CKModel.{u, w} P} (e : V → Set M.W)
    (target : Player) (v : M.W) (ψ : Formula P V) (r : Role) :
    posOk M e target (.main v ψ r) ↔
      if wantsTrue target r = true then v ∈ gameTruthSet M e ψ
      else v ∉ gameTruthSet M e ψ := Iff.rfl

@[simp] lemma posOk_diaAux [DecidableEq V] {M : CKModel.{u, w} P} (e : V → Set M.W)
    (target : Player) (v : M.W) (ψ : Formula P V) (r : Role) :
    posOk M e target (.diaAux v ψ r) ↔
      if wantsTrue target r = true then
        v ∈ M.fallible ∨ ∃ u, (v, u) ∈ M.rel ∧ u ∈ gameTruthSet M e ψ
      else ¬ (v ∈ M.fallible ∨ ∃ u, (v, u) ∈ M.rel ∧ u ∈ gameTruthSet M e ψ) := Iff.rfl

@[simp] lemma posOk_boxAux [DecidableEq V] {M : CKModel.{u, w} P} (e : V → Set M.W)
    (target : Player) (v : M.W) (ψ : Formula P V) (r : Role) :
    posOk M e target (.boxAux v ψ r) ↔
      if wantsTrue target r = true then
        v ∈ M.fallible ∨ ∀ u, (v, u) ∈ M.rel → u ∈ gameTruthSet M e ψ
      else ¬ (v ∈ M.fallible ∨ ∀ u, (v, u) ∈ M.rel → u ∈ gameTruthSet M e ψ) := Iff.rfl

@[simp] lemma posOk_impAux [DecidableEq V] {M : CKModel.{u, w} P} (e : V → Set M.W)
    (target : Player) (v : M.W) (ψ θ : Formula P V) (r : Role) :
    posOk M e target (.impAux v ψ θ r) ↔
      if wantsTrue target r = true then
        v ∈ M.fallible ∨ (v ∈ gameTruthSet M e ψ → v ∈ gameTruthSet M e θ)
      else ¬ (v ∈ M.fallible ∨ (v ∈ gameTruthSet M e ψ → v ∈ gameTruthSet M e θ)) := Iff.rfl

lemma posHolds_of_fallible [DecidableEq V] {M : CKModel.{u, w} P} (e : V → Set M.W)
    {pos : Position P V M.W} (h : pos.world ∈ M.fallible) : posHolds M e pos := by
  cases pos with
  | main v ψ r => exact fallible_subset_gameTruthSet M e ψ h
  | diaAux v ψ r => exact Or.inl h
  | boxAux v ψ r => exact Or.inl h
  | impAux v ψ θ r => exact Or.inl h

lemma posOk_of_fallible [DecidableEq V] {M : CKModel.{u, w} P} (e : V → Set M.W)
    (target : Player) {pos : Position P V M.W} (h : pos.world ∈ M.fallible) :
    posOk M e target pos ↔ wantsTrue target pos.role = true := by
  simp only [posOk]
  split_ifs with hw
  · exact iff_of_true (posHolds_of_fallible e h) hw
  · exact iff_of_false (fun hn ↦ hn (posHolds_of_fallible e h)) hw

lemma owner_eq_dual_of_posOk_terminal [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) (φ : Formula P V) (target : Player)
    (r_sig : Sig.{w} (fixOpsList φ).length) {pos : Position P V M.W}
    (hterm : IsTerminal M env φ pos)
    (hok : posOk M (envSig M env φ target r_sig) target pos) :
    Position.owner M env φ pos = target.dual := by
  classical
  rw [Position.owner_def]
  by_cases hf : pos.world ∈ M.fallible
  · rw [ownerRole_of_fallible M env φ hf]
    have hw : wantsTrue target pos.role = true := (posOk_of_fallible _ target hf).1 hok
    cases target <;> cases hpr : pos.role <;> rw [hpr] at hw <;> simp_all [wantsTrue]
  · rw [isTerminal_iff] at hterm
    cases pos with
    | main v ψ r =>
        change v ∉ M.fallible at hf
        have hor := ownerRole_eq_refuter_iff M env φ (pos := .main v ψ r) hf
        simp only [posOk_main] at hok
        cases ψ with
        | prop p =>
            simp only [gameTruthSet_prop] at hok
            have hr : (Position.main v (.prop p) r).ownerRole M env φ = .refuter ↔
                v ∈ M.val p := by simpa using hor
            cases hro : (Position.main v (.prop p) r).ownerRole M env φ <;>
              cases target <;> cases r <;> simp_all [wantsTrue]
        | var x =>
            cases hfop : findFixOp? x φ with
            | some pr =>
                exfalso; apply hterm (.main v (Formula.fixOp pr.1 x pr.2) r)
                rw [evalStep_iff]; exact ⟨hf, by simp [hfop]⟩
            | none =>
                have hex_v : v ∈ gameTruthSet M (envSig M env φ target r_sig) (.var x) ↔
                    v ∈ env x := by
                  have hfv : x ∉ φ.boundVars := fun h ↦ by
                    obtain ⟨q, hq⟩ :=
                      Option.isSome_iff_exists.1 (findFixOp?_isSome_of_mem_boundVars h)
                    rw [hq] at hfop; cases hfop
                  have hne_ops : ∀ m : ℕ, (hm : m < (fixOpsList φ).length) →
                      (fixOpsList φ)[m].2.1 ≠ x := by
                    intro m hm heq
                    have hmem :=
                      (mem_fixOpsList_iff_mem_subformulas φ _ _ _).1 (List.getElem_mem hm)
                    exact hfv ((Formula.mem_boundVars_iff_exists_fixOp φ x).2
                      ⟨_, _, heq ▸ hmem⟩)
                  have hsub : gameTruthSet M (envSig M env φ target r_sig) (.var x) =
                      gameTruthSet M env (.var x) := by
                    refine envPrefix_eq_of_not_free env φ target _ (Nat.zero_le _)
                      fun m hm _ _ hxf ↦ ?_
                    exact hne_ops m hm (by simpa using hxf)
                  rw [hsub]; simp [hf]
                have hr : (Position.main v (.var x) r).ownerRole M env φ = .refuter ↔
                    v ∈ env x := by simpa [hfop] using hor
                cases hro : (Position.main v (.var x) r).ownerRole M env φ <;>
                  cases target <;> cases r <;> simp_all [wantsTrue]
        | bot =>
            have hr : (Position.main v .bot r).ownerRole M env φ = .refuter ↔ False := by
              simpa using hor
            cases hro : (Position.main v .bot r).ownerRole M env φ <;>
              cases target <;> cases r <;> simp_all [wantsTrue]
        | top =>
            have hr : (Position.main v .top r).ownerRole M env φ = .refuter ↔ True := by
              simpa using hor
            cases hro : (Position.main v .top r).ownerRole M env φ <;>
              cases target <;> cases r <;> simp_all [wantsTrue]
        | neg α =>
            exfalso; apply hterm (.main v α r.dual)
            rw [evalStep_iff]; exact ⟨hf, v, M.le_refl v, rfl⟩
        | and α β | or α β =>
            exfalso; apply hterm (.main v α r)
            rw [evalStep_iff]; exact ⟨hf, Or.inl rfl⟩
        | imp α β =>
            exfalso; apply hterm (.impAux v α β r)
            rw [evalStep_iff]; exact ⟨hf, v, M.le_refl v, rfl⟩
        | box α =>
            exfalso; apply hterm (.boxAux v α r)
            rw [evalStep_iff]; exact ⟨hf, v, M.le_refl v, rfl⟩
        | dia α =>
            exfalso; apply hterm (.diaAux v α r)
            rw [evalStep_iff]; exact ⟨hf, v, M.le_refl v, rfl⟩
        | mu x α | nu x α =>
            exfalso; apply hterm (.main v α r)
            rw [evalStep_iff]; exact ⟨hf, rfl⟩
    | diaAux v ψ r =>
        change v ∉ M.fallible at hf
        have hor := ownerRole_eq_refuter_iff M env φ (pos := .diaAux v ψ r) hf
        simp only [posOk_diaAux] at hok
        have hno_rel : ¬ ∃ u, (v, u) ∈ M.rel := fun ⟨u, hu⟩ ↦
          hterm (.main u ψ r) ((evalStep_iff _ _ _ _ _).2 ⟨hf, u, hu, rfl⟩)
        have hnot_holds : ¬ (v ∈ M.fallible ∨ ∃ u, (v, u) ∈ M.rel ∧
            u ∈ gameTruthSet M (envSig M env φ target r_sig) ψ) := by
          rintro (h | ⟨u, hu, _⟩) <;> [exact hf h; exact hno_rel ⟨u, hu⟩]
        have hr : (Position.diaAux v ψ r).ownerRole M env φ = .refuter ↔ False := by
          simpa using hor
        cases hro : (Position.diaAux v ψ r).ownerRole M env φ <;>
          cases target <;> cases r <;> simp_all [wantsTrue]
    | boxAux v ψ r =>
        change v ∉ M.fallible at hf
        have hor := ownerRole_eq_refuter_iff M env φ (pos := .boxAux v ψ r) hf
        simp only [posOk_boxAux] at hok
        have hno_rel : ∀ u, (v, u) ∉ M.rel := fun u hu ↦
          hterm (.main u ψ r) ((evalStep_iff _ _ _ _ _).2 ⟨hf, u, hu, rfl⟩)
        have hholds : v ∈ M.fallible ∨ ∀ u, (v, u) ∈ M.rel →
            u ∈ gameTruthSet M (envSig M env φ target r_sig) ψ :=
          Or.inr fun u hu ↦ absurd hu (hno_rel u)
        have hr : (Position.boxAux v ψ r).ownerRole M env φ = .refuter ↔ True := by
          simpa using hor
        cases hro : (Position.boxAux v ψ r).ownerRole M env φ <;>
          cases target <;> cases r <;> simp_all [wantsTrue]
    | impAux v ψ θ r =>
        exfalso; apply hterm (.main v θ r)
        rw [evalStep_iff]; exact ⟨hf, Or.inr rfl⟩

/-- Least signature making `pos` hold for `target`, defaulting to `stabSig` if none exists. -/
noncomputable def sigOf {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (M : CKModel.{u, w} P) (env : V → Set M.W) (φ : Formula P V)
    (target : Player) (pos : Position P V M.W) : Sig.{w} (fixOpsList φ).length := by
  classical
  exact if h : Set.Nonempty {r : Sig.{w} (fixOpsList φ).length |
      posOk M (envSig M env φ target r) target pos}
    then WellFounded.min (sigLt_wf.{w} (fixOpsList φ).length) _ h
    else stabSig M (fixOpsList φ).length

lemma posOk_sigOf [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) (φ : Formula P V) (target : Player) {pos : Position P V M.W}
    (hex : ∃ r, posOk M (envSig M env φ target r) target pos) :
    posOk M (envSig M env φ target (sigOf M env φ target pos)) target pos := by
  classical
  have hex' : Set.Nonempty {r : Sig.{w} (fixOpsList φ).length |
      posOk M (envSig M env φ target r) target pos} := hex
  dsimp only [sigOf]
  rw [dite_eq_left hex']
  exact WellFounded.min_mem (sigLt_wf.{w} (fixOpsList φ).length) _ hex'

lemma sigOf_le_of_posOk [DecidableEq P] [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) (φ : Formula P V) (target : Player) {pos : Position P V M.W}
    {r : Sig.{w} (fixOpsList φ).length}
    (hr : posOk M (envSig M env φ target r) target pos) :
    sigLe (sigOf M env φ target pos) r := by
  classical
  have hex' : Set.Nonempty {r' : Sig.{w} (fixOpsList φ).length |
      posOk M (envSig M env φ target r') target pos} := ⟨r, hr⟩
  dsimp only [sigOf]
  rw [dite_eq_left hex']
  exact sigLt_not_lt_imp_le
    (WellFounded.not_lt_min (sigLt_wf.{w} (fixOpsList φ).length) _ hr)

lemma nonFix_preserve_step [DecidableEq V] {M : CKModel.{u, w} P}
    (env : V → Set M.W) (φ : Formula P V) (target : Player) (e : V → Set M.W)
    {pos : Position P V M.W} (hnt : ¬ IsTerminal M env φ pos)
    (hnonfix : (∀ v op x body r, pos = .main v (Formula.fixOp op x body) r → False) ∧
      (∀ v x r, pos = .main v (.var x) r → False))
    (hok : posOk M e target pos) :
    (Position.owner M env φ pos = target →
      ∃ pos', EvalStep M env φ pos pos' ∧ posOk M e target pos') ∧
    (Position.owner M env φ pos = target.dual →
      ∀ pos', EvalStep M env φ pos pos' → posOk M e target pos') := by
  have hf : pos.world ∉ M.fallible := fun h ↦ hnt (isTerminal_of_fallible h)
  have hor := ownerRole_eq_refuter_iff M env φ hf
  rw [Position.owner_def]
  cases pos with
  | main v ψ r =>
      change v ∉ M.fallible at hf
      change (Position.main v ψ r).ownerRole M env φ = .refuter ↔ _ at hor
      cases ψ with
      | prop _ | bot | top =>
          exfalso; apply hnt; intro pos' hs; rw [evalStep_iff] at hs; exact hs.2
      | var x => exact absurd rfl (hnonfix.2 v x r)
      | mu x α => exact absurd rfl (hnonfix.1 v .mu x α r)
      | nu x α => exact absurd rfl (hnonfix.1 v .nu x α r)
      | neg α =>
          have hro : (Position.main v α.neg r).ownerRole M env φ = .refuter := by
            simpa using hor.2 trivial
          rw [hro]
          simp only [posOk_main, gameTruthSet_neg, Set.mem_union, Set.mem_ofPred_eq, hf,
            false_or] at hok ⊢
          constructor
          · intro hown
            have hwt : wantsTrue target r = false := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_forall, Classical.not_not] at hok
            rcases hok with ⟨u, hle, hu⟩
            refine ⟨.main u α r.dual, (evalStep_iff _ _ _ _ _).2 ⟨hf, u, hle, rfl⟩, ?_⟩
            simp only [posOk_main, wantsTrue_dual_role, hwt]
            exact hu
          · intro hown pos' hs
            rw [evalStep_iff] at hs; rcases hs.2 with ⟨u, hle, rfl⟩
            have hwt : wantsTrue target r = true := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, ↓reduceIte] at hok
            simp only [posOk_main, wantsTrue_dual_role, hwt]
            exact hok u hle
      | and α β =>
          have hro : (Position.main v (α.and β) r).ownerRole M env φ = .refuter := by
            simpa using hor.2 trivial
          rw [hro]
          simp only [posOk_main, gameTruthSet_and, Set.mem_union, Set.mem_inter_iff, hf,
            false_or] at hok ⊢
          constructor
          · intro hown
            have hwt : wantsTrue target r = false := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_and] at hok
            by_cases hα : v ∈ gameTruthSet M e α
            · refine ⟨.main v β r, (evalStep_iff _ _ _ _ _).2 ⟨hf, Or.inr rfl⟩, ?_⟩
              simp only [posOk_main, hwt, Bool.false_eq_true, ↓reduceIte]
              exact hok hα
            · refine ⟨.main v α r, (evalStep_iff _ _ _ _ _).2 ⟨hf, Or.inl rfl⟩, ?_⟩
              simp only [posOk_main, hwt, Bool.false_eq_true, ↓reduceIte]
              exact hα
          · intro hown pos' hs
            rw [evalStep_iff] at hs; rcases hs.2 with rfl | rfl <;>
              · have hwt : wantsTrue target r = true := by
                  cases target <;> cases r <;> simp_all [wantsTrue]
                simp_all
      | or α β =>
          have hro : (Position.main v (α.or β) r).ownerRole M env φ = .verifier := by
            cases h : (Position.main v (α.or β) r).ownerRole M env φ with
            | verifier => rfl
            | refuter => exfalso; exact (hor.1 h)
          rw [hro]
          simp only [posOk_main, gameTruthSet_or, Set.mem_union, hf, false_or] at hok ⊢
          constructor
          · intro hown
            have hwt : wantsTrue target r = true := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, ↓reduceIte] at hok
            rcases hok with hα | hβ
            · refine ⟨.main v α r, (evalStep_iff _ _ _ _ _).2 ⟨hf, Or.inl rfl⟩, ?_⟩
              simp only [posOk_main, hwt, ↓reduceIte]; exact hα
            · refine ⟨.main v β r, (evalStep_iff _ _ _ _ _).2 ⟨hf, Or.inr rfl⟩, ?_⟩
              simp only [posOk_main, hwt, ↓reduceIte]; exact hβ
          · intro hown pos' hs
            rw [evalStep_iff] at hs; rcases hs.2 with rfl | rfl <;>
              · have hwt : wantsTrue target r = false := by
                  cases target <;> cases r <;> simp_all [wantsTrue]
                simp_all
      | imp α β =>
          have hro : (Position.main v (α.imp β) r).ownerRole M env φ = .refuter := by
            simpa using hor.2 trivial
          rw [hro]
          simp only [posOk_main, gameTruthSet_imp, Set.mem_union, Set.mem_ofPred_eq, hf,
            false_or] at hok ⊢
          constructor
          · intro hown
            have hwt : wantsTrue target r = false := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_forall, not_or] at hok
            rcases hok with ⟨u, hle, huf, himp⟩
            refine ⟨.impAux u α β r, (evalStep_iff _ _ _ _ _).2 ⟨hf, u, hle, rfl⟩, ?_⟩
            simp only [posOk_impAux, hwt, Bool.false_eq_true, ↓reduceIte, not_or]
            exact ⟨huf, fun h ↦ himp.2 (h himp.1)⟩
          · intro hown pos' hs
            rw [evalStep_iff] at hs; rcases hs.2 with ⟨u, hle, rfl⟩
            have hwt : wantsTrue target r = true := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, ↓reduceIte] at hok
            simp only [posOk_impAux, hwt, ↓reduceIte]
            exact hok u hle
      | box α =>
          have hro : (Position.main v α.box r).ownerRole M env φ = .refuter := by
            simpa using hor.2 trivial
          rw [hro]
          simp only [posOk_main, gameTruthSet_box, Set.mem_union, Set.mem_ofPred_eq, hf,
            false_or] at hok ⊢
          constructor
          · intro hown
            have hwt : wantsTrue target r = false := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_forall, not_or] at hok
            rcases hok with ⟨u, hle, huf, u', hu'r, hu'n⟩
            refine ⟨.boxAux u α r, (evalStep_iff _ _ _ _ _).2 ⟨hf, u, hle, rfl⟩, ?_⟩
            simp only [posOk_boxAux, hwt, Bool.false_eq_true, ↓reduceIte, not_or]
            exact ⟨huf, fun h ↦ hu'n (h u' hu'r)⟩
          · intro hown pos' hs
            rw [evalStep_iff] at hs; rcases hs.2 with ⟨u, hle, rfl⟩
            have hwt : wantsTrue target r = true := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, ↓reduceIte] at hok
            simp only [posOk_boxAux, hwt, ↓reduceIte]
            exact hok u hle
      | dia α =>
          have hro : (Position.main v α.dia r).ownerRole M env φ = .refuter := by
            simpa using hor.2 trivial
          rw [hro]
          simp only [posOk_main, gameTruthSet_dia, Set.mem_union, Set.mem_ofPred_eq, hf,
            false_or] at hok ⊢
          constructor
          · intro hown
            have hwt : wantsTrue target r = false := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_forall, not_or] at hok
            rcases hok with ⟨u, hle, huf, hu⟩
            refine ⟨.diaAux u α r, (evalStep_iff _ _ _ _ _).2 ⟨hf, u, hle, rfl⟩, ?_⟩
            simp only [posOk_diaAux, hwt, Bool.false_eq_true, ↓reduceIte, not_or]
            exact ⟨huf, hu⟩
          · intro hown pos' hs
            rw [evalStep_iff] at hs; rcases hs.2 with ⟨u, hle, rfl⟩
            have hwt : wantsTrue target r = true := by
              cases target <;> cases r <;> simp_all [wantsTrue]
            simp only [hwt, ↓reduceIte] at hok
            simp only [posOk_diaAux, hwt, ↓reduceIte]
            exact hok u hle
  | diaAux v ψ r =>
      change v ∉ M.fallible at hf
      change (Position.diaAux v ψ r).ownerRole M env φ = .refuter ↔ _ at hor
      have hro : (Position.diaAux v ψ r).ownerRole M env φ = .verifier := by
        cases h : (Position.diaAux v ψ r).ownerRole M env φ with
        | verifier => rfl
        | refuter => exfalso; exact (hor.1 h)
      rw [hro]
      simp only [posOk_diaAux, hf, false_or] at hok ⊢
      constructor
      · intro hown
        have hwt : wantsTrue target r = true := by
          cases target <;> cases r <;> simp_all [wantsTrue]
        simp only [hwt, ↓reduceIte] at hok
        rcases hok with ⟨u, hr, hu⟩
        refine ⟨.main u ψ r, (evalStep_iff _ _ _ _ _).2 ⟨hf, u, hr, rfl⟩, ?_⟩
        simp only [posOk_main, hwt, ↓reduceIte]; exact hu
      · intro hown pos' hs
        rw [evalStep_iff] at hs; rcases hs.2 with ⟨u, hr, rfl⟩
        have hwt : wantsTrue target r = false := by
          cases target <;> cases r <;> simp_all [wantsTrue]
        simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_exists, not_and] at hok
        simp only [posOk_main, hwt, Bool.false_eq_true, ↓reduceIte]
        exact hok u hr
  | boxAux v ψ r =>
      change v ∉ M.fallible at hf
      change (Position.boxAux v ψ r).ownerRole M env φ = .refuter ↔ _ at hor
      have hro : (Position.boxAux v ψ r).ownerRole M env φ = .refuter := by
        simpa using hor.2 trivial
      rw [hro]
      simp only [posOk_boxAux, hf, false_or] at hok ⊢
      constructor
      · intro hown
        have hwt : wantsTrue target r = false := by
          cases target <;> cases r <;> simp_all [wantsTrue]
        simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_forall] at hok
        rcases hok with ⟨u, hr, hu⟩
        refine ⟨.main u ψ r, (evalStep_iff _ _ _ _ _).2 ⟨hf, u, hr, rfl⟩, ?_⟩
        simp only [posOk_main, hwt, Bool.false_eq_true, ↓reduceIte]; exact hu
      · intro hown pos' hs
        rw [evalStep_iff] at hs; rcases hs.2 with ⟨u, hr, rfl⟩
        have hwt : wantsTrue target r = true := by
          cases target <;> cases r <;> simp_all [wantsTrue]
        simp only [hwt, ↓reduceIte] at hok
        simp only [posOk_main, hwt, ↓reduceIte]
        exact hok u hr
  | impAux v α β r =>
      change v ∉ M.fallible at hf
      change (Position.impAux v α β r).ownerRole M env φ = .refuter ↔ _ at hor
      have hro : (Position.impAux v α β r).ownerRole M env φ = .verifier := by
        cases h : (Position.impAux v α β r).ownerRole M env φ with
        | verifier => rfl
        | refuter => exfalso; exact (hor.1 h)
      rw [hro]
      simp only [posOk_impAux, hf, false_or] at hok ⊢
      constructor
      · intro hown
        have hwt : wantsTrue target r = true := by
          cases target <;> cases r <;> simp_all [wantsTrue]
        simp only [hwt, ↓reduceIte] at hok
        by_cases hα : v ∈ gameTruthSet M e α
        · refine ⟨.main v β r, (evalStep_iff _ _ _ _ _).2 ⟨hf, Or.inr rfl⟩, ?_⟩
          simp only [posOk_main, hwt, ↓reduceIte]; exact hok hα
        · refine ⟨.main v α r.dual, (evalStep_iff _ _ _ _ _).2 ⟨hf, Or.inl rfl⟩, ?_⟩
          simp only [posOk_main, wantsTrue_dual_role, hwt]; exact hα
      · intro hown pos' hs
        rw [evalStep_iff] at hs; rcases hs.2 with rfl | rfl
        · have hwt : wantsTrue target r = false := by
            cases target <;> cases r <;> simp_all [wantsTrue]
          simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_imp] at hok
          simp only [posOk_main, wantsTrue_dual_role, hwt]; exact hok.1
        · have hwt : wantsTrue target r = false := by
            cases target <;> cases r <;> simp_all [wantsTrue]
          simp only [hwt, Bool.false_eq_true, ↓reduceIte, not_imp] at hok
          simp only [posOk_main, hwt, Bool.false_eq_true, ↓reduceIte]; exact hok.2

end PositionLemmas

end Papers.arxiv_2308_16697
