module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Agata Ciabattoni, Didier
   Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti,
   Revantha Ramanayake, "Internal and External Calculi: Ordering the Jungle without Being Lost
   in Translations", arXiv:2312.03426, https://arxiv.org/abs/2312.03426, DOI:
   https://doi.org/10.18778/0138-0680.2025.02. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03426.IntuitionisticDefs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Relation

/-!
# Intuitionistic Logic IL: Labeled Calculus `L(IL)`, Structural Rules, and Refinement

Formalizes the labeled sequent calculus $\mathsf{L(IL)}$ and its proof-theoretic transformations
from Sections 2.7 and 3.4 of Lyon et al. (`arXiv:2312.03426`, DOI
`10.18778/0138-0680.2025.02`):

- Labeled sequents `LILSeq`, Kripke satisfaction `LILSeq.Holds`, and $\mathsf{L(IL)}$
  (`LILDerivH`, `LILDeriv`) with soundness (`LILDeriv.sound`).
- Admissibility of labeled structural rules (Fig. `fig:lab-struc-rules`): `lsub`, `wkRel`, `wkL`,
  `wkR`, invertibility, `ctrRel`, `ctrL`, `ctrR`, and monotonicity lifting `lift`.
- Theorem `thm:seq-to-lab-k` (`SILDeriv.toLILDeriv`): translation from $\mathsf{S(IL)}$ to
  $\mathsf{L(IL)}$.
- Directed paths (`DirectedPath`), extended calculus `LILExtDeriv`, refined calculus
  $\mathsf{L'(IL)}$ (`LILPrimeDeriv`), and Lemma `lem:refine-labeled-int`
  (`LILExtDeriv.toLILPrimeDeriv`, `LILDeriv.toLILPrimeDeriv`).
- Formal counterexample to an earlier-draft $(\bot_l)$ variant with an extraneous $w \leq u$ atom
  (already corrected in `arXiv:2312.03426v2`): `not_draftLILPrimeDeriv_bot_imp_var` alongside
  `draftLILDeriv_bot_imp_var` and `lilPrimeDeriv_bot_imp_var`.

## Formalization Notes

- `main_BSL.tex` (`arXiv:2312.03426v2`, `fig:labeled-calculus-Int`, lines 2494–2497) prints
  $(\bot_l)$ as $\mathcal{R}, \Gamma, w : \bot \Rightarrow \Delta$, matching `LILDerivH.botL` and
  `LILPrimeDeriv.botL` verbatim. An earlier draft version included an extraneous relational atom
  $w \leq u$ in the antecedent, which breaks Lemma `lem:refine-labeled-int` (eliminating
  $\mathsf{ref}$ renders $\bot \supset p$ unprovable, witnessed by `DraftLILDeriv`,
  `DraftLILPrimeDeriv`, and `not_draftLILPrimeDeriv_bot_imp_var`).
-/

public section
namespace Papers.arxiv_2312_03426
universe u v w
/-! ### Section 3.4: Labeled Sequents and `L(IL)` -/
section LabeledSequents
/-- A labeled intuitionistic sequent $\mathcal{R}, \Gamma \Rightarrow \Delta$
(`main_BSL.tex:2481-2578`). -/
@[ext]
structure LILSeq (P : Type u) (L : Type v) : Type (max u v) where
  /-- Multiset of relational atoms $w \leq u$. -/
  rels : Multiset (L × L)
  /-- Multiset of antecedent labeled formulas $w : A$. -/
  ant : Multiset (L × IntFormula P)
  /-- Multiset of succedent labeled formulas $w : A$. -/
  suc : Multiset (L × IntFormula P)
namespace LILSeq
variable {P : Type u} {L : Type v}

/-- Predicate stating that label `u` occurs in `S` (in any relational atom or labeled formula). -/
def occurs (S : LILSeq P L) (u : L) : Prop :=
  (∃ e ∈ S.rels, e.1 = u ∨ e.2 = u) ∨ (∃ p ∈ S.ant, p.1 = u) ∨ (∃ q ∈ S.suc, q.1 = u)

/-- Unfolding characterization of `LILSeq.occurs`. -/
lemma occurs_iff (S : LILSeq P L) (u : L) : S.occurs u ↔
    (∃ e ∈ S.rels, e.1 = u ∨ e.2 = u) ∨ (∃ p ∈ S.ant, p.1 = u) ∨ (∃ q ∈ S.suc, q.1 = u) := by
  cases S; exact Iff.rfl

/-- Negated characterization of `LILSeq.occurs`. -/
lemma not_occurs_iff {R : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)} {u : L} :
    ¬ (LILSeq.mk R Γ Δ).occurs u ↔
      (∀ e ∈ R, e.1 ≠ u ∧ e.2 ≠ u) ∧ (∀ p ∈ Γ, p.1 ≠ u) ∧ (∀ q ∈ Δ, q.1 ≠ u) := by
  simp only [occurs, not_or, not_exists, not_and]

private lemma not_occurs_rel_drop {R R' : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)}
    {u : L} (h : ¬ (LILSeq.mk (R + R') Γ Δ).occurs u) : ¬ (LILSeq.mk R Γ Δ).occurs u := by
  rw [not_occurs_iff] at h ⊢; exact ⟨fun e he ↦ h.1 e (by simp [he]), h.2⟩
private lemma not_occurs_ant_drop {R : Multiset (L × L)} {Γ Γ' Δ : Multiset (L × IntFormula P)}
    {u : L} (h : ¬ (LILSeq.mk R (Γ + Γ') Δ).occurs u) : ¬ (LILSeq.mk R Γ Δ).occurs u := by
  rw [not_occurs_iff] at h ⊢; exact ⟨h.1, fun p hp ↦ h.2.1 p (by simp [hp]), h.2.2⟩
private lemma not_occurs_suc_drop {R : Multiset (L × L)} {Γ Δ Δ' : Multiset (L × IntFormula P)}
    {u : L} (h : ¬ (LILSeq.mk R Γ (Δ + Δ')).occurs u) : ¬ (LILSeq.mk R Γ Δ).occurs u := by
  rw [not_occurs_iff] at h ⊢; exact ⟨h.1, h.2.1, fun q hq ↦ h.2.2 q (by simp [hq])⟩

/-- Applying a label substitution `f : L → L` to all relational atoms and labeled formulas. -/
def substLabel (f : L → L) (S : LILSeq P L) : LILSeq P L :=
  ⟨S.rels.map (Prod.map f f), S.ant.map (Prod.map f id), S.suc.map (Prod.map f id)⟩
/-- Definitional expansion of `LILSeq.substLabel`. -/
lemma substLabel_def (f : L → L) (S : LILSeq P L) : S.substLabel f =
    ⟨S.rels.map (Prod.map f f), S.ant.map (Prod.map f id), S.suc.map (Prod.map f id)⟩ := by
  cases S; unfold substLabel; rfl
/-- Label substitution by `id` is the identity. -/
@[simp] lemma substLabel_id (S : LILSeq P L) : S.substLabel id = S := by
  cases S; ext <;> simp [substLabel]
/-- Embed a Gentzen sequent `s : SILSeq P` at a single label `w : L`. -/
def embed (w : L) (s : SILSeq P) : LILSeq P L := ⟨0, s.1.map (w, ·), s.2.map (w, ·)⟩
/-- Definitional expansion of `LILSeq.embed`. -/
lemma embed_def (w : L) (s : SILSeq P) :
    embed w s = ⟨0, s.1.map (w, ·), s.2.map (w, ·)⟩ := by unfold embed; rfl
/-- Embedding a single-formula Gentzen sequent `⇒ A` at label `w`. -/
@[simp] lemma embed_zero_singleton (w : L) (A : IntFormula P) :
    embed w (0, {A}) = ⟨0, 0, {(w, A)}⟩ := by simp [embed_def]
/-- Kripke satisfaction of a labeled sequent under world interpretation `ι : L → W`. -/
def Holds {W : Type w} [Preorder W] (V : P → UpperSet W) (ι : L → W) (S : LILSeq P L) : Prop :=
  (∀ r ∈ S.rels, ι r.1 ≤ ι r.2) → (∀ p ∈ S.ant, IntFormula.Forces V (ι p.1) p.2) →
    ∃ q ∈ S.suc, IntFormula.Forces V (ι q.1) q.2
/-- Unfolding characterization of `LILSeq.Holds`. -/
lemma holds_iff {W : Type w} [Preorder W] (V : P → UpperSet W) (ι : L → W) (S : LILSeq P L) :
    S.Holds V ι ↔ ((∀ r ∈ S.rels, ι r.1 ≤ ι r.2) →
      (∀ p ∈ S.ant, IntFormula.Forces V (ι p.1) p.2) →
      ∃ q ∈ S.suc, IntFormula.Forces V (ι q.1) q.2) := by cases S; exact Iff.rfl

/-- Over an infinite label type, there is always a label fresh for `S` and outside `avoid`. -/
lemma exists_fresh [Infinite L] (S : LILSeq P L) (avoid : List L) :
    ∃ u : L, ¬ S.occurs u ∧ u ∉ avoid := by
  classical
  let used : Finset L := S.rels.toFinset.image Prod.fst ∪ S.rels.toFinset.image Prod.snd ∪
    S.ant.toFinset.image Prod.fst ∪ S.suc.toFinset.image Prod.fst ∪ avoid.toFinset
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset used
  refine ⟨u, ?_, fun h ↦ hu (by simp [used, h])⟩
  simp only [used, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset, List.mem_toFinset,
    not_or, not_exists, not_and] at hu
  intro h; rcases h with ⟨e, he, h | h⟩ | ⟨p, hp, h⟩ | ⟨q, hq, h⟩ <;> [exact hu.1.1.1.1 e he h;
    exact hu.1.1.1.2 e he h; exact hu.1.1.2 p hp h; exact hu.1.2 q hq h]
private lemma map_rels_update [DecidableEq L] {R : Multiset (L × L)} {u u' : L} {f : L → L}
    (hu : ∀ e ∈ R, e.1 ≠ u ∧ e.2 ≠ u) :
    R.map (Prod.map (Function.update f u u') (Function.update f u u')) = R.map (Prod.map f f) :=
  Multiset.map_congr rfl fun e he ↦ by
    simp [Prod.map, Function.update_of_ne (hu e he).1, Function.update_of_ne (hu e he).2]
private lemma map_forms_update [DecidableEq L] {M : Multiset (L × IntFormula P)} {u u' : L}
    {f : L → L} (hu : ∀ p ∈ M, p.1 ≠ u) :
    M.map (Prod.map (Function.update f u u') id) = M.map (Prod.map f id) :=
  Multiset.map_congr rfl fun p hp ↦ by simp [Prod.map, Function.update_of_ne (hu p hp)]
end LILSeq
private lemma multiset_add_two_eq {α : Type*} {s₁ s₂ : Multiset α} {a b c : α}
    (h : s₁ + {a} + {b} = s₂ + {c}) : (b = c ∧ s₁ + {a} = s₂) ∨
      (a = c ∧ s₁ + {b} = s₂) ∨ ∃ t, s₁ = t + {c} ∧ s₂ = t + {a} + {b} := by
  rcases multiset_add_singleton_eq h with ⟨rfl, h₁⟩ | ⟨t₁, ht₁, rfl⟩
  · exact Or.inl ⟨rfl, h₁⟩
  · rcases multiset_add_singleton_eq ht₁ with ⟨rfl, rfl⟩ | ⟨t₂, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨t₂, rfl, by ac_rfl⟩)
/-- Height-indexed derivability in the labeled sequent calculus $\mathsf{L(IL)}$
(`fig:labeled-calculus-Int`, `main_BSL.tex:2484-2578`). -/
inductive LILDerivH {P : Type u} {L : Type v} : ℕ → LILSeq P L → Prop where
  | id {n} (p : P) (w u : L) (R Γ Δ) :
      LILDerivH n ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩
  | botL {n} (w : L) (R Γ Δ) : LILDerivH n ⟨R, Γ + {(w, .bot)}, Δ⟩
  | impR {n} {A B : IntFormula P} {w u : L} {R Γ Δ} :
      ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u →
      LILDerivH n ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ →
      LILDerivH (n + 1) ⟨R, Γ, Δ + {(w, A.imp B)}⟩
  | orL {n} {A B : IntFormula P} {w : L} {R Γ Δ} : LILDerivH n ⟨R, Γ + {(w, A)}, Δ⟩ →
      LILDerivH n ⟨R, Γ + {(w, B)}, Δ⟩ → LILDerivH (n + 1) ⟨R, Γ + {(w, A.or B)}, Δ⟩
  | orR {n} {A B : IntFormula P} {w : L} {R Γ Δ} :
      LILDerivH n ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩ → LILDerivH (n + 1) ⟨R, Γ, Δ + {(w, A.or B)}⟩
  | andL {n} {A B : IntFormula P} {w : L} {R Γ Δ} :
      LILDerivH n ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩ → LILDerivH (n + 1) ⟨R, Γ + {(w, A.and B)}, Δ⟩
  | andR {n} {A B : IntFormula P} {w : L} {R Γ Δ} : LILDerivH n ⟨R, Γ, Δ + {(w, A)}⟩ →
      LILDerivH n ⟨R, Γ, Δ + {(w, B)}⟩ → LILDerivH (n + 1) ⟨R, Γ, Δ + {(w, A.and B)}⟩
  | impL {n} {A B : IntFormula P} {w u : L} {R Γ Δ} :
      LILDerivH n ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩ →
      LILDerivH n ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩ →
      LILDerivH (n + 1) ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ⟩
  | ref {n} (w : L) {R Γ Δ} : LILDerivH n ⟨R + {(w, w)}, Γ, Δ⟩ → LILDerivH (n + 1) ⟨R, Γ, Δ⟩
  | tra {n} (w u v : L) {R Γ Δ} : LILDerivH n ⟨R + {(w, u)} + {(u, v)} + {(w, v)}, Γ, Δ⟩ →
      LILDerivH (n + 1) ⟨R + {(w, u)} + {(u, v)}, Γ, Δ⟩
/-- Derivability in $\mathsf{L(IL)}$ (existential over derivation height). -/
def LILDeriv {P : Type u} {L : Type v} (S : LILSeq P L) : Prop := ∃ n, LILDerivH n S
/-- Unfolding characterization of `LILDeriv`. -/
lemma lilDeriv_iff {P : Type u} {L : Type v} {S : LILSeq P L} :
    LILDeriv S ↔ ∃ n, LILDerivH n S := Iff.rfl
/-- Construct a `LILDeriv` from a height-indexed derivation `LILDerivH n S`. -/
lemma LILDeriv.of_height {P : Type u} {L : Type v} {n : ℕ} {S : LILSeq P L}
    (d : LILDerivH n S) : LILDeriv S := ⟨n, d⟩
/-- Extract an existential height witness from `LILDeriv S`. -/
lemma LILDeriv.exists_height {P : Type u} {L : Type v} {S : LILSeq P L}
    (d : LILDeriv S) : ∃ n, LILDerivH n S := d
private lemma forall_add_sing {α : Type*} {p : α → Prop} {s : Multiset α} {a : α}
    (hs : ∀ x ∈ s, p x) (ha : p a) : ∀ x ∈ s + {a}, p x := fun x hx ↦
  (Multiset.mem_add.mp hx).elim (hs x) (fun h ↦ Multiset.mem_singleton.mp h ▸ ha)
namespace LILDerivH
variable {P : Type u} {L : Type v}
/-- Height monotonicity for `LILDerivH`. -/
theorem mono {n m : ℕ} {S : LILSeq P L} (hnm : n ≤ m) (d : LILDerivH n S) : LILDerivH m S := by
  induction d generalizing m with
  | id p w u R Γ Δ => exact .id p w u R Γ Δ
  | botL w R Γ Δ => exact .botL w R Γ Δ
  | impR hf _ ih => cases m with | zero => omega | succ _ => exact .impR hf (ih (by omega))
  | orL _ _ ih₁ ih₂ =>
    cases m with | zero => omega | succ _ => exact .orL (ih₁ (by omega)) (ih₂ (by omega))
  | orR _ ih => cases m with | zero => omega | succ _ => exact .orR (ih (by omega))
  | andL _ ih => cases m with | zero => omega | succ _ => exact .andL (ih (by omega))
  | andR _ _ ih₁ ih₂ =>
    cases m with | zero => omega | succ _ => exact .andR (ih₁ (by omega)) (ih₂ (by omega))
  | impL _ _ ih₁ ih₂ =>
    cases m with | zero => omega | succ _ => exact .impL (ih₁ (by omega)) (ih₂ (by omega))
  | ref w _ ih => cases m with | zero => omega | succ _ => exact .ref w (ih (by omega))
  | tra w u v _ ih => cases m with | zero => omega | succ _ => exact .tra w u v (ih (by omega))

/-- Soundness of height-indexed $\mathsf{L(IL)}$ wrt intuitionistic Kripke models. -/
theorem sound {W : Type w} [Preorder W] (V : P → UpperSet W) {n : ℕ} {S : LILSeq P L}
    (d : LILDerivH n S) : ∀ ι : L → W, S.Holds V ι := by
  induction d with
  | id p w u R Γ Δ => intro ι hR hΓ; exact ⟨(u, .var p), by simp,
      (hΓ (w, .var p) (by simp)).mono (hR (w, u) (by simp))⟩
  | botL w R Γ Δ =>
    intro ι _ hΓ; exact (IntFormula.forces_bot V (ι w) (hΓ (w, .bot) (by simp))).elim
  | @impR _ A B w u R Γ Δ hf _ ih =>
    classical
    intro ι hR hΓ
    by_cases hΔ : ∃ q ∈ Δ, IntFormula.Forces V (ι q.1) q.2
    · obtain ⟨q, hq, hFq⟩ := hΔ; exact ⟨q, by simp [hq], hFq⟩
    · refine ⟨(w, A.imp B), by simp, fun v hwv hvA ↦ ?_⟩
      let ι' : L → W := Function.update ι u v
      rw [LILSeq.not_occurs_iff] at hf
      have huw : w ≠ u := hf.2.2 (w, A.imp B) (by simp)
      obtain ⟨q, hq, hFq⟩ := ih ι'
        (forall_add_sing (fun e he ↦ by
          simpa [ι', Function.update_of_ne (hf.1 e he).1, Function.update_of_ne (hf.1 e he).2]
            using hR e he) (by simpa [ι', Function.update_of_ne huw] using hwv))
        (forall_add_sing (fun p hp ↦ by
          simpa [ι', Function.update_of_ne (hf.2.1 p hp)] using hΓ p hp) (by simpa [ι'] using hvA))
      rcases Multiset.mem_add.mp hq with hq | hq
      · rw [show ι' q.1 = ι q.1 from Function.update_of_ne (hf.2.2 q (by simp [hq])) _ _] at hFq
        exact (hΔ ⟨q, hq, hFq⟩).elim
      · obtain rfl := Multiset.mem_singleton.mp hq; simpa [ι'] using hFq
  | @orL _ A B w R Γ Δ _ _ ih₁ ih₂ =>
    intro ι hR hΓ
    have hΓ' : ∀ p ∈ Γ, IntFormula.Forces V (ι p.1) p.2 := fun p hp ↦ hΓ p (by simp [hp])
    rcases hΓ (w, A.or B) (by simp) with hA | hB
    · exact ih₁ ι hR (forall_add_sing hΓ' hA)
    · exact ih₂ ι hR (forall_add_sing hΓ' hB)
  | @orR _ A B w R Γ Δ _ ih =>
    intro ι hR hΓ; obtain ⟨q, hq, hFq⟩ := ih ι hR hΓ
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hq
    rcases hq with (hq | rfl) | rfl
    · exact ⟨q, by simp [hq], hFq⟩
    · exact ⟨(w, A.or B), by simp, Or.inl hFq⟩
    · exact ⟨(w, A.or B), by simp, Or.inr hFq⟩
  | @andL _ A B w R Γ Δ _ ih =>
    intro ι hR hΓ; have hAB := hΓ (w, A.and B) (by simp)
    exact ih ι hR (forall_add_sing
      (forall_add_sing (fun p hp ↦ hΓ p (by simp [hp])) hAB.1) hAB.2)
  | @andR _ A B w R Γ Δ _ _ ih₁ ih₂ =>
    intro ι hR hΓ; obtain ⟨q₁, hq₁, hFq₁⟩ := ih₁ ι hR hΓ; obtain ⟨q₂, hq₂, hFq₂⟩ := ih₂ ι hR hΓ
    rcases Multiset.mem_add.mp hq₁ with hq₁ | hq₁
    · exact ⟨q₁, by simp [hq₁], hFq₁⟩
    · obtain rfl := Multiset.mem_singleton.mp hq₁
      rcases Multiset.mem_add.mp hq₂ with hq₂ | hq₂
      · exact ⟨q₂, by simp [hq₂], hFq₂⟩
      · obtain rfl := Multiset.mem_singleton.mp hq₂; exact ⟨(w, A.and B), by simp, ⟨hFq₁, hFq₂⟩⟩
  | @impL _ A B w u R Γ Δ _ _ ih₁ ih₂ =>
    intro ι hR hΓ; obtain ⟨q, hq, hFq⟩ := ih₂ ι hR hΓ
    rcases Multiset.mem_add.mp hq with hq | hq
    · exact ⟨q, hq, hFq⟩
    · obtain rfl := Multiset.mem_singleton.mp hq
      exact ih₁ ι hR (forall_add_sing hΓ ((hΓ (w, A.imp B) (by simp)) (hR (w, u) (by simp)) hFq))
  | ref w _ ih => intro ι hR hΓ; exact ih ι (forall_add_sing hR le_rfl) hΓ
  | tra w u v _ ih =>
    intro ι hR hΓ
    exact ih ι (forall_add_sing hR ((hR (w, u) (by simp)).trans (hR (u, v) (by simp)))) hΓ

/-- Height-preserving label substitution $\mathsf{lsub}$ (Figure `fig:lab-struc-rules`). -/
theorem lsub [Infinite L] {n : ℕ} {S : LILSeq P L} (d : LILDerivH n S) (f : L → L) :
    LILDerivH n (S.substLabel f) := by
  induction d generalizing f with
  | id p w u R Γ Δ => simpa [LILSeq.substLabel] using id p (f w) (f u) _ _ _
  | botL w R Γ Δ => simpa [LILSeq.substLabel] using botL (f w) _ _ _
  | @impR k A B w u R Γ Δ hf _ ih =>
    classical
    obtain ⟨u', hu', _⟩ :=
      LILSeq.exists_fresh ((LILSeq.mk R Γ (Δ + {(w, A.imp B)})).substLabel f) []
    rw [LILSeq.not_occurs_iff] at hf
    have huΔ : ∀ q ∈ Δ, q.1 ≠ u := fun q hq ↦ hf.2.2 q (by simp [hq])
    have huw : w ≠ u := hf.2.2 (w, A.imp B) (by simp)
    have hsub := ih (Function.update f u u')
    have heq : (LILSeq.mk (R + {(w, u)}) (Γ + {(u, A)}) (Δ + {(u, B)})).substLabel
        (Function.update f u u') = ⟨R.map (Prod.map f f) + {(f w, u')},
        Γ.map (Prod.map f _root_.id) + {(u', A)}, Δ.map (Prod.map f _root_.id) + {(u', B)}⟩ := by
      ext <;> simp only [LILSeq.substLabel, Multiset.map_add, Multiset.map_singleton,
        LILSeq.map_rels_update hf.1, LILSeq.map_forms_update hf.2.1, LILSeq.map_forms_update huΔ,
        Prod.map_apply, id_eq, Function.update_of_ne huw, Function.update_self]
    rw [heq] at hsub
    simpa [LILSeq.substLabel] using impR (by simpa [LILSeq.substLabel] using hu') hsub
  | orL _ _ ih₁ ih₂ =>
    simpa [LILSeq.substLabel] using
      orL (by simpa [LILSeq.substLabel] using ih₁ f) (by simpa [LILSeq.substLabel] using ih₂ f)
  | orR _ ih => simpa [LILSeq.substLabel] using orR (by simpa [LILSeq.substLabel] using ih f)
  | andL _ ih => simpa [LILSeq.substLabel] using andL (by simpa [LILSeq.substLabel] using ih f)
  | andR _ _ ih₁ ih₂ =>
    simpa [LILSeq.substLabel] using
      andR (by simpa [LILSeq.substLabel] using ih₁ f) (by simpa [LILSeq.substLabel] using ih₂ f)
  | impL _ _ ih₁ ih₂ =>
    simpa [LILSeq.substLabel] using
      impL (by simpa [LILSeq.substLabel] using ih₁ f) (by simpa [LILSeq.substLabel] using ih₂ f)
  | ref w _ ih =>
    simpa [LILSeq.substLabel] using ref (f w) (by simpa [LILSeq.substLabel] using ih f)
  | tra w u v _ ih =>
    simpa [LILSeq.substLabel] using
      tra (f w) (f u) (f v) (by simpa [LILSeq.substLabel] using ih f)

section Structural

variable {n : ℕ} {R : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)}

private lemma castRels {R₁ R₂ : Multiset (L × L)} (h : R₁ = R₂) (d : LILDerivH n ⟨R₁, Γ, Δ⟩) :
    LILDerivH n ⟨R₂, Γ, Δ⟩ := h ▸ d
private lemma castAnt {Γ₁ Γ₂ : Multiset (L × IntFormula P)} (h : Γ₁ = Γ₂)
    (d : LILDerivH n ⟨R, Γ₁, Δ⟩) : LILDerivH n ⟨R, Γ₂, Δ⟩ := h ▸ d
private lemma castSuc {Δ₁ Δ₂ : Multiset (L × IntFormula P)} (h : Δ₁ = Δ₂)
    (d : LILDerivH n ⟨R, Γ, Δ₁⟩) : LILDerivH n ⟨R, Γ, Δ₂⟩ := h ▸ d

private lemma rename_impR [Infinite L] {A B : IntFormula P} {w u : L}
    (hf : ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u)
    (d₀ : LILDerivH n ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩) (u' : L) :
    LILDerivH n ⟨R + {(w, u')}, Γ + {(u', A)}, Δ + {(u', B)}⟩ := by
  classical
  rw [LILSeq.not_occurs_iff] at hf
  have huΔ : ∀ q ∈ Δ, q.1 ≠ u := fun q hq ↦ hf.2.2 q (by simp [hq])
  have huw : w ≠ u := hf.2.2 (w, A.imp B) (by simp)
  have heq : (LILSeq.mk (R + {(w, u)}) (Γ + {(u, A)}) (Δ + {(u, B)})).substLabel
      (Function.update _root_.id u u') = ⟨R + {(w, u')}, Γ + {(u', A)}, Δ + {(u', B)}⟩ := by
    ext <;> simp only [LILSeq.substLabel, Multiset.map_add, Multiset.map_singleton,
      LILSeq.map_rels_update hf.1, LILSeq.map_forms_update hf.2.1, LILSeq.map_forms_update huΔ,
      Prod.map_id, Multiset.map_id', Prod.map_apply, id_eq,
      Function.update_of_ne huw, Function.update_self]
  exact heq ▸ d₀.lsub (Function.update _root_.id u u')

/-- Simultaneous height-preserving weakening of relations, antecedents, and succedents. -/
theorem wk [Infinite L] (d : LILDerivH n ⟨R, Γ, Δ⟩) (R' : Multiset (L × L))
    (Γ' Δ' : Multiset (L × IntFormula P)) : LILDerivH n ⟨R + R', Γ + Γ', Δ + Δ'⟩ := by
  induction n using Nat.strong_induction_on generalizing R Γ Δ with
  | ind n ih =>
    generalize hS : LILSeq.mk R Γ Δ = S at d
    cases d with
    | id p w u R₀ Γ₀ Δ₀ => cases hS; exact (((id p w u (R₀ + R') (Γ₀ + Γ') (Δ₀ + Δ')).castRels
        (by ac_rfl)).castAnt (by ac_rfl)).castSuc (by ac_rfl)
    | botL w _ Γ₀ _ => cases hS; exact (botL w (R + R') (Γ₀ + Γ') (Δ + Δ')).castAnt (by ac_rfl)
    | @impR k A B w u _ _ Δ₀ hf d₀ =>
      cases hS
      obtain ⟨u', hu', _⟩ :=
        LILSeq.exists_fresh (LILSeq.mk (R + R') (Γ + Γ') (Δ₀ + Δ' + {(w, A.imp B)})) []
      exact (impR hu' ((((ih k (by omega) (rename_impR hf d₀ u')).castRels
        (by ac_rfl)).castAnt (by ac_rfl)).castSuc (by ac_rfl))).castSuc (by ac_rfl)
    | @orL k A B w _ Γ₀ _ d₁ d₂ => cases hS; exact (orL (A := A) (B := B) (w := w) (Γ := Γ₀ + Γ')
        ((ih k (by omega) d₁).castAnt (by ac_rfl))
        ((ih k (by omega) d₂).castAnt (by ac_rfl))).castAnt (by ac_rfl)
    | @orR k A B w _ _ Δ₀ d₀ => cases hS; exact (orR (A := A) (B := B) (w := w) (Δ := Δ₀ + Δ')
        ((ih k (by omega) d₀).castSuc (by ac_rfl))).castSuc (by ac_rfl)
    | @andL k A B w _ Γ₀ _ d₀ => cases hS; exact (andL (A := A) (B := B) (w := w) (Γ := Γ₀ + Γ')
        ((ih k (by omega) d₀).castAnt (by ac_rfl))).castAnt (by ac_rfl)
    | @andR k A B w _ _ Δ₀ d₁ d₂ => cases hS; exact (andR (A := A) (B := B) (w := w) (Δ := Δ₀ + Δ')
        ((ih k (by omega) d₁).castSuc (by ac_rfl))
        ((ih k (by omega) d₂).castSuc (by ac_rfl))).castSuc (by ac_rfl)
    | @impL k A B w u R₀ Γ₀ _ d₁ d₂ =>
      cases hS
      exact ((impL (A := A) (B := B) (w := w) (u := u) (R := R₀ + R') (Γ := Γ₀ + Γ') (Δ := Δ + Δ')
        (((ih k (by omega) d₁).castRels (by ac_rfl)).castAnt (by ac_rfl))
        ((((ih k (by omega) d₂).castRels (by ac_rfl)).castAnt (by ac_rfl)).castSuc
          (by ac_rfl))).castRels (by ac_rfl)).castAnt (by ac_rfl)
    | @ref k w _ _ _ d₀ => cases hS; exact ref w ((ih k (by omega) d₀).castRels (by ac_rfl))
    | @tra k w u v R₀ _ _ d₀ => cases hS; exact (tra w u v (R := R₀ + R')
        ((ih k (by omega) d₀).castRels (by ac_rfl))).castRels (by ac_rfl)

/-- Height-preserving relational weakening in $\mathsf{L(IL)}$. -/
theorem wkRel [Infinite L] (d : LILDerivH n ⟨R, Γ, Δ⟩) (e : L × L) :
    LILDerivH n ⟨R + {e}, Γ, Δ⟩ := by simpa using d.wk {e} 0 0
/-- Height-preserving left weakening $\mathsf{wk}_l$ (Figure `fig:lab-struc-rules`). -/
theorem wkL [Infinite L] (d : LILDerivH n ⟨R, Γ, Δ⟩) (x : L × IntFormula P) :
    LILDerivH n ⟨R, Γ + {x}, Δ⟩ := by simpa using d.wk 0 {x} 0
/-- Height-preserving right weakening $\mathsf{wk}_r$ (Figure `fig:lab-struc-rules`). -/
theorem wkR [Infinite L] (d : LILDerivH n ⟨R, Γ, Δ⟩) (x : L × IntFormula P) :
    LILDerivH n ⟨R, Γ, Δ + {x}⟩ := by simpa using d.wk 0 0 {x}
/-- Height-preserving multiset left weakening in $\mathsf{L(IL)}$. -/
theorem wkLMultiset [Infinite L] (d : LILDerivH n ⟨R, Γ, Δ⟩) (Θ : Multiset (L × IntFormula P)) :
    LILDerivH n ⟨R, Γ + Θ, Δ⟩ := by simpa using d.wk 0 Θ 0
/-- Height-preserving multiset right weakening in $\mathsf{L(IL)}$. -/
theorem wkRMultiset [Infinite L] (d : LILDerivH n ⟨R, Γ, Δ⟩) (Θ : Multiset (L × IntFormula P)) :
    LILDerivH n ⟨R, Γ, Δ + Θ⟩ := by simpa using d.wk 0 0 Θ

private lemma inv_ant_replace {w : L} {F : IntFormula P} (Θ : Multiset (L × IntFormula P))
    (hΘ : ∀ x ∈ Θ, x.1 = w) (hVar : ∀ p, F ≠ .var p) (hBot : F ≠ .bot)
    (hImp : ∀ A B : IntFormula P, F ≠ A.imp B)
    (hOr : ∀ k A B R₀ Γ₀ Δ₀, F = A.or B →
      LILDerivH k ⟨R₀, Γ₀ + {(w, A)}, Δ₀⟩ → LILDerivH k ⟨R₀, Γ₀ + {(w, B)}, Δ₀⟩ →
      LILDerivH (k + 1) ⟨R₀, Γ₀ + Θ, Δ₀⟩)
    (hAnd : ∀ k A B R₀ Γ₀ Δ₀, F = A.and B →
      LILDerivH k ⟨R₀, Γ₀ + {(w, A)} + {(w, B)}, Δ₀⟩ → LILDerivH (k + 1) ⟨R₀, Γ₀ + Θ, Δ₀⟩)
    (d : LILDerivH n ⟨R, Γ + {(w, F)}, Δ⟩) : LILDerivH n ⟨R, Γ + Θ, Δ⟩ := by
  generalize hS : LILSeq.mk R (Γ + {(w, F)}) Δ = S at d
  induction d generalizing R Γ Δ with
  | id p x y R₀ _ Δ₀ =>
    obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΓ with ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · exact (hVar p (Prod.mk.inj hEq).2).elim
    · exact (id p x y R₀ (t + Θ) Δ₀).castAnt (by ac_rfl)
  | botL x _ _ _ =>
    obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΓ with ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · exact (hBot (Prod.mk.inj hEq).2).elim
    · exact (botL x R (t + Θ) Δ).castAnt (by ac_rfl)
  | @impR _ C D x u _ _ Δ₀ hf _ ih =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    have hf' : ¬ (LILSeq.mk R (Γ + Θ) (Δ₀ + {(x, C.imp D)})).occurs u := by
      rw [LILSeq.not_occurs_iff] at hf ⊢
      exact ⟨hf.1, fun p hp ↦ (Multiset.mem_add.mp hp).elim (fun h ↦ hf.2.1 p (by simp [h]))
        (fun h ↦ hΘ p h ▸ hf.2.1 (w, F) (by simp)), hf.2.2⟩
    exact impR hf' ((ih (R := R + {(x, u)}) (Γ := Γ + {(u, C)}) (Δ := Δ₀ + {(u, D)})
      (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt (by ac_rfl))
  | @orL k C D x _ _ _ d₁ d₂ ih₁ ih₂ =>
    obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΓ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨rfl, hF⟩ := Prod.mk.inj hEq; exact hOr k C D R Γ Δ hF d₁ d₂
    · exact (orL (A := C) (B := D) (w := x) (Γ := t + Θ)
        ((ih₁ (R := R) (Γ := t + {(x, C)}) (Δ := Δ) (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt
          (by ac_rfl))
        ((ih₂ (R := R) (Γ := t + {(x, D)}) (Δ := Δ) (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt
          (by ac_rfl))).castAnt (by ac_rfl)
  | orR _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact orR (ih rfl)
  | @andL k C D x _ _ _ d₀ ih =>
    obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΓ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨rfl, hF⟩ := Prod.mk.inj hEq; exact hAnd k C D R Γ Δ hF d₀
    · exact (andL (A := C) (B := D) (w := x) (Γ := t + Θ)
        ((ih (R := R) (Γ := t + {(x, C)} + {(x, D)}) (Δ := Δ)
          (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt (by ac_rfl))).castAnt (by ac_rfl)
  | andR _ _ ih₁ ih₂ => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact andR (ih₁ rfl) (ih₂ rfl)
  | @impL _ C D x y _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΓ with ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · exact (hImp C D (Prod.mk.inj hEq).2).elim
    · exact (impL (A := C) (B := D) (w := x) (u := y) (Γ := t + Θ)
        ((ih₁ (R := _) (Γ := t + {(x, C.imp D)} + {(y, D)}) (Δ := Δ)
          (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt (by ac_rfl))
        ((ih₂ (R := _) (Γ := t + {(x, C.imp D)}) (Δ := Δ + {(y, C)})
          (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt (by ac_rfl))).castAnt (by ac_rfl)
  | ref x _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact ref x (ih rfl)
  | tra x y z _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact tra x y z (ih rfl)

private lemma inv_suc_replace {w : L} {F : IntFormula P} (Θ : Multiset (L × IntFormula P))
    (hΘ : ∀ x ∈ Θ, x.1 = w) (hVar : ∀ p, F ≠ .var p) (hImp : ∀ A B : IntFormula P, F ≠ A.imp B)
    (hOr : ∀ k A B R₀ Γ₀ Δ₀, F = A.or B →
      LILDerivH k ⟨R₀, Γ₀, Δ₀ + {(w, A)} + {(w, B)}⟩ → LILDerivH (k + 1) ⟨R₀, Γ₀, Δ₀ + Θ⟩)
    (hAnd : ∀ k A B R₀ Γ₀ Δ₀, F = A.and B →
      LILDerivH k ⟨R₀, Γ₀, Δ₀ + {(w, A)}⟩ → LILDerivH k ⟨R₀, Γ₀, Δ₀ + {(w, B)}⟩ →
      LILDerivH (k + 1) ⟨R₀, Γ₀, Δ₀ + Θ⟩)
    (d : LILDerivH n ⟨R, Γ, Δ + {(w, F)}⟩) : LILDerivH n ⟨R, Γ, Δ + Θ⟩ := by
  generalize hS : LILSeq.mk R Γ (Δ + {(w, F)}) = S at d
  induction d generalizing R Γ Δ with
  | id p x y R₀ Γ₀ _ =>
    obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΔ with ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · exact (hVar p (Prod.mk.inj hEq).2).elim
    · exact (id p x y R₀ Γ₀ (t + Θ)).castSuc (by ac_rfl)
  | botL x _ Γ₀ _ => obtain ⟨rfl, rfl, _⟩ := LILSeq.mk.inj hS; exact botL x R Γ₀ _
  | @impR _ C D x u _ _ _ hf _ ih =>
    obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΔ with ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · exact (hImp C D (Prod.mk.inj hEq).2).elim
    · have hf' : ¬ (LILSeq.mk R Γ (t + Θ + {(x, C.imp D)})).occurs u := by
        rw [LILSeq.not_occurs_iff] at hf ⊢
        refine ⟨hf.1, hf.2.1, fun q hq ↦ ?_⟩
        rcases Multiset.mem_add.mp hq with hq | hq
        · rcases Multiset.mem_add.mp hq with h | h
          · exact hf.2.2 q (by simp [h])
          · exact hΘ q h ▸ hf.2.2 (w, F) (by simp)
        · obtain rfl := Multiset.mem_singleton.mp hq; exact hf.2.2 (x, C.imp D) (by simp)
      exact (impR hf' ((ih (R := R + {(x, u)}) (Γ := Γ + {(u, C)}) (Δ := t + {(u, D)})
        (LILSeq.ext rfl rfl (by ac_rfl))).castSuc (by ac_rfl))).castSuc (by ac_rfl)
  | orL _ _ ih₁ ih₂ => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact orL (ih₁ rfl) (ih₂ rfl)
  | @orR k C D x _ _ _ d₀ ih =>
    obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΔ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨rfl, hF⟩ := Prod.mk.inj hEq; exact hOr k C D R Γ Δ hF d₀
    · exact (orR (A := C) (B := D) (w := x) (Δ := t + Θ)
        ((ih (R := R) (Γ := Γ) (Δ := t + {(x, C)} + {(x, D)})
          (LILSeq.ext rfl rfl (by ac_rfl))).castSuc (by ac_rfl))).castSuc (by ac_rfl)
  | andL _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact andL (ih rfl)
  | @andR k C D x _ _ _ d₁ d₂ ih₁ ih₂ =>
    obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hΔ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨rfl, hF⟩ := Prod.mk.inj hEq; exact hAnd k C D R Γ Δ hF d₁ d₂
    · exact (andR (A := C) (B := D) (w := x) (Δ := t + Θ)
        ((ih₁ (R := R) (Γ := Γ) (Δ := t + {(x, C)}) (LILSeq.ext rfl rfl (by ac_rfl))).castSuc
          (by ac_rfl))
        ((ih₂ (R := R) (Γ := Γ) (Δ := t + {(x, D)}) (LILSeq.ext rfl rfl (by ac_rfl))).castSuc
          (by ac_rfl))).castSuc (by ac_rfl)
  | @impL _ C D x y _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    exact impL (A := C) (B := D) (w := x) (u := y) (Δ := Δ + Θ) (ih₁ rfl)
      ((ih₂ (R := _) (Γ := _) (Δ := Δ + {(y, C)}) (LILSeq.ext rfl rfl (by ac_rfl))).castSuc
        (by ac_rfl))
  | ref x _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact ref x (ih rfl)
  | tra x y z _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact tra x y z (ih rfl)

/-- Height-preserving invertibility of `orL` in $\mathsf{L(IL)}$. -/
theorem inv_orL {w : L} {A B : IntFormula P} (d : LILDerivH n ⟨R, Γ + {(w, A.or B)}, Δ⟩) :
    LILDerivH n ⟨R, Γ + {(w, A)}, Δ⟩ ∧ LILDerivH n ⟨R, Γ + {(w, B)}, Δ⟩ :=
  ⟨inv_ant_replace {(w, A)} (by simp) (by rintro _ ⟨⟩) (by rintro ⟨⟩) (by rintro _ _ ⟨⟩)
      (fun k _ _ _ _ _ h d₁ _ ↦ by cases h; exact d₁.mono (Nat.le_succ k))
      (fun _ _ _ _ _ _ h _ ↦ by cases h) d,
    inv_ant_replace {(w, B)} (by simp) (by rintro _ ⟨⟩) (by rintro ⟨⟩) (by rintro _ _ ⟨⟩)
      (fun k _ _ _ _ _ h _ d₂ ↦ by cases h; exact d₂.mono (Nat.le_succ k))
      (fun _ _ _ _ _ _ h _ ↦ by cases h) d⟩
/-- Height-preserving invertibility of `andL` in $\mathsf{L(IL)}$. -/
theorem inv_andL {w : L} {A B : IntFormula P} (d : LILDerivH n ⟨R, Γ + {(w, A.and B)}, Δ⟩) :
    LILDerivH n ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩ :=
  (inv_ant_replace ({(w, A)} + {(w, B)}) (by simp) (by rintro _ ⟨⟩) (by rintro ⟨⟩)
    (by rintro _ _ ⟨⟩) (fun _ _ _ _ _ _ h _ _ ↦ by cases h)
    (fun k _ _ _ _ _ h d₀ ↦ by cases h; exact (d₀.mono (Nat.le_succ k)).castAnt (by ac_rfl))
    d).castAnt (by ac_rfl)
/-- Height-preserving invertibility of `orR` in $\mathsf{L(IL)}$. -/
theorem inv_orR {w : L} {A B : IntFormula P} (d : LILDerivH n ⟨R, Γ, Δ + {(w, A.or B)}⟩) :
    LILDerivH n ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩ :=
  (inv_suc_replace ({(w, A)} + {(w, B)}) (by simp) (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)
    (fun k _ _ _ _ _ h d₀ ↦ by cases h; exact (d₀.mono (Nat.le_succ k)).castSuc (by ac_rfl))
    (fun _ _ _ _ _ _ h _ _ ↦ by cases h) d).castSuc (by ac_rfl)
/-- Height-preserving invertibility of `andR` in $\mathsf{L(IL)}$. -/
theorem inv_andR {w : L} {A B : IntFormula P} (d : LILDerivH n ⟨R, Γ, Δ + {(w, A.and B)}⟩) :
    LILDerivH n ⟨R, Γ, Δ + {(w, A)}⟩ ∧ LILDerivH n ⟨R, Γ, Δ + {(w, B)}⟩ :=
  ⟨inv_suc_replace {(w, A)} (by simp) (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)
      (fun _ _ _ _ _ _ h _ ↦ by cases h)
      (fun k _ _ _ _ _ h d₁ _ ↦ by cases h; exact d₁.mono (Nat.le_succ k)) d,
    inv_suc_replace {(w, B)} (by simp) (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)
      (fun _ _ _ _ _ _ h _ ↦ by cases h)
      (fun k _ _ _ _ _ h _ d₂ ↦ by cases h; exact d₂.mono (Nat.le_succ k)) d⟩

/-- Height-preserving invertibility of `impR` in $\mathsf{L(IL)}$. -/
theorem inv_impR [Infinite L] {w u : L} {A B : IntFormula P}
    (hu : ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u)
    (d : LILDerivH n ⟨R, Γ, Δ + {(w, A.imp B)}⟩) :
    LILDerivH n ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ := by
  induction n using Nat.strong_induction_on generalizing R Γ Δ w u with
  | ind n ih =>
    generalize hS : LILSeq.mk R Γ (Δ + {(w, A.imp B)}) = S at d
    cases d with
    | id p x y R₀ Γ₀ _ =>
      obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
      rcases multiset_add_singleton_eq hΔ with ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
      · cases (Prod.mk.inj hEq).2
      · exact (((id p x y (R₀ + {(w, u)}) (Γ₀ + {(u, A)}) (t + {(u, B)})).castRels
          (by ac_rfl)).castAnt (by ac_rfl)).castSuc (by ac_rfl)
    | botL x _ Γ₀ _ => obtain ⟨rfl, rfl, _⟩ := LILSeq.mk.inj hS; exact (botL x (R + {(w, u)})
        (Γ₀ + {(u, A)}) (Δ + {(u, B)})).castAnt (by ac_rfl)
    | @impR k C D x v _ _ _ hf d₀ =>
      obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
      rcases multiset_add_singleton_eq hΔ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
      · obtain ⟨rfl, hF⟩ := Prod.mk.inj hEq; cases hF; exact (rename_impR hf d₀ u).mono (by omega)
      · obtain ⟨v', hv', hne⟩ := LILSeq.exists_fresh
          (LILSeq.mk (R + {(w, u)}) (Γ + {(u, A)}) (t + {(x, C.imp D)} + {(u, B)})) [u]
        have hne' : v' ≠ u := by simpa using hne
        have hu' : ¬ (LILSeq.mk (R + {(x, v')}) (Γ + {(v', C)})
            (t + {(v', D)} + {(w, A.imp B)})).occurs u := by
          rw [LILSeq.not_occurs_iff] at hu ⊢
          exact ⟨forall_add_sing hu.1 ⟨hu.2.2 (x, C.imp D) (by simp), hne'⟩,
            forall_add_sing hu.2.1 hne',
            forall_add_sing (forall_add_sing (fun q hq ↦ hu.2.2 q (by simp [hq])) hne')
              (hu.2.2 (w, A.imp B) (by simp))⟩
        have hstep := ih k (Nat.lt_succ_self k) hu' ((rename_impR hf d₀ v').castSuc (by ac_rfl))
        have hv'' : ¬ (LILSeq.mk (R + {(w, u)}) (Γ + {(u, A)})
            (t + {(u, B)} + {(x, C.imp D)})).occurs v' := by
          rwa [show t + {(u, B)} + {(x, C.imp D)} = t + {(x, C.imp D)} + {(u, B)} by ac_rfl]
        exact (impR hv'' (((hstep.castRels (by ac_rfl)).castAnt (by ac_rfl)).castSuc
          (by ac_rfl))).castSuc (by ac_rfl)
    | @orL k C D x _ Γ₀ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      have hfu : ∀ Z, ¬ (LILSeq.mk R (Γ₀ + {(x, Z)}) (Δ + {(w, A.imp B)})).occurs u := fun Z ↦ by
        rw [LILSeq.not_occurs_iff] at hu ⊢
        exact ⟨hu.1, forall_add_sing (fun p hp ↦ hu.2.1 p (by simp [hp]))
          (hu.2.1 (x, C.or D) (by simp)), hu.2.2⟩
      exact (orL (A := C) (B := D) (w := x) (Γ := Γ₀ + {(u, A)})
        ((ih k (Nat.lt_succ_self k) (hfu C) d₁).castAnt (by ac_rfl))
        ((ih k (Nat.lt_succ_self k) (hfu D) d₂).castAnt (by ac_rfl))).castAnt (by ac_rfl)
    | @orR k C D x _ _ _ d₀ =>
      obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
      rcases multiset_add_singleton_eq hΔ with ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
      · cases (Prod.mk.inj hEq).2
      · have hfu : ¬ (LILSeq.mk R Γ (t + {(x, C)} + {(x, D)} + {(w, A.imp B)})).occurs u := by
          rw [LILSeq.not_occurs_iff] at hu ⊢
          have hx := hu.2.2 (x, C.or D) (by simp)
          exact ⟨hu.1, hu.2.1, forall_add_sing (forall_add_sing (forall_add_sing
            (fun q hq ↦ hu.2.2 q (by simp [hq])) hx) hx) (hu.2.2 (w, A.imp B) (by simp))⟩
        exact (orR (A := C) (B := D) (w := x) (Δ := t + {(u, B)})
          ((ih k (Nat.lt_succ_self k) hfu (d₀.castSuc (by ac_rfl))).castSuc (by ac_rfl))).castSuc
          (by ac_rfl)
    | @andL k C D x _ Γ₀ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      have hfu : ¬ (LILSeq.mk R (Γ₀ + {(x, C)} + {(x, D)}) (Δ + {(w, A.imp B)})).occurs u := by
        rw [LILSeq.not_occurs_iff] at hu ⊢
        have hx := hu.2.1 (x, C.and D) (by simp)
        exact ⟨hu.1, forall_add_sing (forall_add_sing (fun p hp ↦ hu.2.1 p (by simp [hp])) hx) hx,
          hu.2.2⟩
      exact (andL (A := C) (B := D) (w := x) (Γ := Γ₀ + {(u, A)})
        ((ih k (Nat.lt_succ_self k) hfu d₀).castAnt (by ac_rfl))).castAnt (by ac_rfl)
    | @andR k C D x _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
      rcases multiset_add_singleton_eq hΔ with ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
      · cases (Prod.mk.inj hEq).2
      · have hfu : ∀ Z, ¬ (LILSeq.mk R Γ (t + {(x, Z)} + {(w, A.imp B)})).occurs u := fun Z ↦ by
          rw [LILSeq.not_occurs_iff] at hu ⊢
          exact ⟨hu.1, hu.2.1, forall_add_sing (forall_add_sing
            (fun q hq ↦ hu.2.2 q (by simp [hq])) (hu.2.2 (x, C.and D) (by simp)))
            (hu.2.2 (w, A.imp B) (by simp))⟩
        exact (andR (A := C) (B := D) (w := x) (Δ := t + {(u, B)})
          ((ih k (Nat.lt_succ_self k) (hfu C) (d₁.castSuc (by ac_rfl))).castSuc (by ac_rfl))
          ((ih k (Nat.lt_succ_self k) (hfu D) (d₂.castSuc (by ac_rfl))).castSuc (by ac_rfl))
          ).castSuc (by ac_rfl)
    | @impL k C D x y R₀ Γ₀ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      have hfu₁ : ¬ (LILSeq.mk (R₀ + {(x, y)}) (Γ₀ + {(x, C.imp D)} + {(y, D)})
          (Δ + {(w, A.imp B)})).occurs u := by
        rw [LILSeq.not_occurs_iff] at hu ⊢
        exact ⟨hu.1, forall_add_sing hu.2.1 (hu.1 (x, y) (by simp)).2, hu.2.2⟩
      have hfu₂ : ¬ (LILSeq.mk (R₀ + {(x, y)}) (Γ₀ + {(x, C.imp D)})
          (Δ + {(y, C)} + {(w, A.imp B)})).occurs u := by
        rw [LILSeq.not_occurs_iff] at hu ⊢
        exact ⟨hu.1, hu.2.1, forall_add_sing (forall_add_sing (fun q hq ↦ hu.2.2 q (by simp [hq]))
          (hu.1 (x, y) (by simp)).2) (hu.2.2 (w, A.imp B) (by simp))⟩
      exact ((impL (A := C) (B := D) (w := x) (u := y) (R := R₀ + {(w, u)})
        (Γ := Γ₀ + {(u, A)}) (Δ := Δ + {(u, B)})
        (((ih k (Nat.lt_succ_self k) hfu₁ d₁).castRels (by ac_rfl)).castAnt (by ac_rfl))
        ((((ih k (Nat.lt_succ_self k) hfu₂ (d₂.castSuc (by ac_rfl))).castRels (by ac_rfl)).castAnt
          (by ac_rfl)).castSuc (by ac_rfl))).castRels (by ac_rfl)).castAnt (by ac_rfl)
    | @ref k x _ _ _ d₀ =>
      classical
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      have hnotLoop : ∀ {z}, z ≠ u →
          ¬ (LILSeq.mk (R + {(z, z)}) Γ (Δ + {(w, A.imp B)})).occurs u := fun hzu ↦ by
        rw [LILSeq.not_occurs_iff] at hu ⊢; exact ⟨forall_add_sing hu.1 ⟨hzu, hzu⟩, hu.2⟩
      by_cases hxu : x = u
      · subst hxu
        obtain ⟨x', _, hne⟩ := LILSeq.exists_fresh (LILSeq.mk R Γ (Δ + {(w, A.imp B)})) [x]
        have hx'ne : x' ≠ x := by simpa using hne
        rw [LILSeq.not_occurs_iff] at hu
        have d₀' := d₀.lsub (Function.update _root_.id x x')
        have heq : (LILSeq.mk (R + {(x, x)}) Γ (Δ + {(w, A.imp B)})).substLabel
            (Function.update _root_.id x x') = ⟨R + {(x', x')}, Γ, Δ + {(w, A.imp B)}⟩ := by
          ext <;> simp only [LILSeq.substLabel, Multiset.map_add, Multiset.map_singleton,
            LILSeq.map_rels_update hu.1, LILSeq.map_forms_update hu.2.1,
            LILSeq.map_forms_update hu.2.2, Prod.map_id, Multiset.map_id', Prod.map_apply, id_eq,
            Function.update_self]
        rw [heq] at d₀'
        exact ref x' ((ih k (Nat.lt_succ_self k) (hnotLoop hx'ne) d₀').castRels (by ac_rfl))
      · exact ref x ((ih k (Nat.lt_succ_self k) (hnotLoop hxu) d₀).castRels (by ac_rfl))
    | @tra k x y z R₀ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      have hfu : ¬ (LILSeq.mk (R₀ + {(x, y)} + {(y, z)} + {(x, z)}) Γ
          (Δ + {(w, A.imp B)})).occurs u := by
        rw [LILSeq.not_occurs_iff] at hu ⊢
        exact ⟨forall_add_sing hu.1 ⟨(hu.1 (x, y) (by simp)).1, (hu.1 (y, z) (by simp)).2⟩, hu.2⟩
      exact (tra x y z (R := R₀ + {(w, u)})
        ((ih k (Nat.lt_succ_self k) hfu d₀).castRels (by ac_rfl))).castRels (by ac_rfl)

/-- Height-preserving relational contraction in $\mathsf{L(IL)}$. -/
theorem ctrRel {e : L × L} (d : LILDerivH n ⟨R + {e} + {e}, Γ, Δ⟩) :
    LILDerivH n ⟨R + {e}, Γ, Δ⟩ := by
  induction n using Nat.strong_induction_on generalizing R Γ Δ e with
  | ind n ih =>
    generalize hS : LILSeq.mk (R + {e} + {e}) Γ Δ = S at d
    cases d with
    | id p x y _ _ _ =>
      obtain ⟨hR, rfl, rfl⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hR with ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩
      · exact id p x y R _ _
      · exact (id p x y (t + {e}) _ _).castRels (by ac_rfl)
    | botL x _ _ _ => obtain ⟨_, rfl, rfl⟩ := LILSeq.mk.inj hS; exact botL x _ _ _
    | @impR k A B w u _ _ Δ₀ hf d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      exact impR (LILSeq.not_occurs_rel_drop hf) ((ih k (Nat.lt_succ_self k) (R := R + {(w, u)})
        (e := e) (d₀.castRels (by ac_rfl))).castRels (by ac_rfl))
    | @orL k _ _ _ _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      exact orL (ih k (by omega) d₁) (ih k (by omega) d₂)
    | @orR k _ _ _ _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact orR (ih k (by omega) d₀)
    | @andL k _ _ _ _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact andL (ih k (by omega) d₀)
    | @andR k _ _ _ _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      exact andR (ih k (by omega) d₁) (ih k (by omega) d₂)
    | @impL k A B x y _ _ _ d₁ d₂ =>
      obtain ⟨hR, rfl, rfl⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hR with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact impL (ih k (by omega) d₁) (ih k (by omega) d₂)
      · exact (impL (A := A) (B := B) (w := x) (u := y) (R := t + {e})
          ((ih k (by omega) (R := t + {(x, y)}) (e := e) (d₁.castRels (by ac_rfl))).castRels
            (by ac_rfl))
          ((ih k (by omega) (R := t + {(x, y)}) (e := e) (d₂.castRels (by ac_rfl))).castRels
            (by ac_rfl))).castRels (by ac_rfl)
    | @ref k x _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      exact ref x ((ih k (by omega) (R := R + {(x, x)}) (e := e) (d₀.castRels (by ac_rfl))).castRels
        (by ac_rfl))
    | @tra k x y z _ _ _ d₀ =>
      obtain ⟨hR, rfl, rfl⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hR with ⟨rfl, hR₁⟩ | ⟨t₁, rfl, hR₁⟩
      · rcases multiset_add_singleton_eq hR₁ with ⟨hxy, rfl⟩ | ⟨t, rfl, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          have c₁ := ih k (by omega) (R := R + {(z, z)}) (e := (z, z)) (d₀.castRels (by ac_rfl))
          exact (ih k (by omega) (R := R) (e := (z, z)) c₁).mono (Nat.le_succ k)
        · exact (tra x y z (R := t) ((ih k (by omega) (R := t + {(x, y)} + {(x, z)}) (e := (y, z))
            (d₀.castRels (by ac_rfl))).castRels (by ac_rfl))).castRels (by ac_rfl)
      · rcases multiset_add_dup_eq hR₁.symm with ⟨rfl, rfl⟩ | ⟨t₂, rfl, rfl⟩
        · exact (tra x y z (R := t₁) ((ih k (by omega) (R := t₁ + {(y, z)} + {(x, z)}) (e := (x, y))
            (d₀.castRels (by ac_rfl))).castRels (by ac_rfl))).castRels (by ac_rfl)
        · exact (tra x y z (R := t₂ + {e}) ((ih k (by omega)
            (R := t₂ + {(x, y)} + {(y, z)} + {(x, z)}) (e := e)
            (d₀.castRels (by ac_rfl))).castRels (by ac_rfl))).castRels (by ac_rfl)

/-- Height-preserving left contraction $\mathsf{ctr}_l$ (Figure `fig:lab-struc-rules`). -/
theorem ctrL {x : L × IntFormula P} (d : LILDerivH n ⟨R, Γ + {x} + {x}, Δ⟩) :
    LILDerivH n ⟨R, Γ + {x}, Δ⟩ := by
  induction n using Nat.strong_induction_on generalizing R Γ Δ x with
  | ind n ih =>
    generalize hS : LILSeq.mk R (Γ + {x} + {x}) Δ = S at d
    cases d with
    | id p w u _ _ _ =>
      obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΓ with ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩
      · exact id p w u _ Γ _
      · exact (id p w u _ (t + {x}) _).castAnt (by ac_rfl)
    | botL w _ _ _ =>
      obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΓ with ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩
      · exact botL w _ Γ _
      · exact (botL w _ (t + {x}) _).castAnt (by ac_rfl)
    | @impR k A B w u _ _ Δ₀ hf d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      exact impR (LILSeq.not_occurs_ant_drop hf) ((ih k (by omega) (Γ := Γ + {(u, A)}) (x := x)
        (d₀.castAnt (by ac_rfl))).castAnt (by ac_rfl))
    | @orL k A B w _ _ _ d₁ d₂ =>
      obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΓ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact orL (ih k (by omega) (inv_orL (Γ := Γ + {(w, A)}) (d₁.castAnt (by ac_rfl))).1)
          (ih k (by omega) (inv_orL (Γ := Γ + {(w, B)}) (d₂.castAnt (by ac_rfl))).2)
      · exact (orL (A := A) (B := B) (w := w) (Γ := t + {x})
          ((ih k (by omega) (Γ := t + {(w, A)}) (x := x) (d₁.castAnt (by ac_rfl))).castAnt
            (by ac_rfl))
          ((ih k (by omega) (Γ := t + {(w, B)}) (x := x) (d₂.castAnt (by ac_rfl))).castAnt
            (by ac_rfl))).castAnt (by ac_rfl)
    | @orR k _ _ _ _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact orR (ih k (by omega) d₀)
    | @andL k A B w _ _ _ d₀ =>
      obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΓ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · have p := inv_andL (Γ := Γ + {(w, A)} + {(w, B)}) (d₀.castAnt (by ac_rfl))
        have c₁ := ih k (by omega) (Γ := Γ + {(w, B)} + {(w, B)}) (x := (w, A))
          (p.castAnt (by ac_rfl))
        exact andL (ih k (by omega) (Γ := Γ + {(w, A)}) (x := (w, B)) (c₁.castAnt (by ac_rfl)))
      · exact (andL (A := A) (B := B) (w := w) (Γ := t + {x})
          ((ih k (by omega) (Γ := t + {(w, A)} + {(w, B)}) (x := x)
            (d₀.castAnt (by ac_rfl))).castAnt (by ac_rfl))).castAnt (by ac_rfl)
    | @andR k _ _ _ _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      exact andR (ih k (by omega) d₁) (ih k (by omega) d₂)
    | @impL k A B w u _ _ _ d₁ d₂ =>
      obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΓ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact impL (A := A) (B := B) (w := w) (u := u) (Γ := Γ)
          ((ih k (by omega) (Γ := Γ + {(u, B)}) (x := (w, A.imp B))
            (d₁.castAnt (by ac_rfl))).castAnt (by ac_rfl))
          (ih k (by omega) d₂)
      · exact (impL (A := A) (B := B) (w := w) (u := u) (Γ := t + {x})
          ((ih k (by omega) (Γ := t + {(w, A.imp B)} + {(u, B)}) (x := x)
            (d₁.castAnt (by ac_rfl))).castAnt (by ac_rfl))
          ((ih k (by omega) (Γ := t + {(w, A.imp B)}) (x := x)
            (d₂.castAnt (by ac_rfl))).castAnt (by ac_rfl))).castAnt (by ac_rfl)
    | @ref k w _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact ref w (ih k (by omega) d₀)
    | @tra k w u v _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact tra w u v (ih k (by omega) d₀)

/-- Height-preserving right contraction $\mathsf{ctr}_r$ (Figure `fig:lab-struc-rules`). -/
theorem ctrR [Infinite L] {x : L × IntFormula P} (d : LILDerivH n ⟨R, Γ, Δ + {x} + {x}⟩) :
    LILDerivH n ⟨R, Γ, Δ + {x}⟩ := by
  induction n using Nat.strong_induction_on generalizing R Γ Δ x with
  | ind n ih =>
    generalize hS : LILSeq.mk R Γ (Δ + {x} + {x}) = S at d
    cases d with
    | id p w u _ _ _ =>
      obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΔ with ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩
      · exact id p w u _ _ Δ
      · exact (id p w u _ _ (t + {x})).castSuc (by ac_rfl)
    | botL w _ _ _ => obtain ⟨rfl, rfl, _⟩ := LILSeq.mk.inj hS; exact botL w _ _ _
    | @impR k A B w u _ _ _ hf d₀ =>
      obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · classical
        obtain ⟨v, hv, _⟩ := LILSeq.exists_fresh
          (LILSeq.mk (R + {(w, u)}) (Γ + {(u, A)}) (Δ + {(u, B)} + {(w, A.imp B)})) [u]
        have hstep := inv_impR hv (d₀.castSuc (by ac_rfl))
        rw [LILSeq.not_occurs_iff] at hv
        have hvΔ : ∀ q ∈ Δ + {(u, B)}, q.1 ≠ v := fun q hq ↦ hv.2.2 q (by simp [hq])
        have hvw : w ≠ v := hv.2.2 (w, A.imp B) (by simp)
        have hsub := hstep.lsub (Function.update _root_.id v u)
        have heq : (LILSeq.mk (R + {(w, u)} + {(w, v)}) (Γ + {(u, A)} + {(v, A)})
            (Δ + {(u, B)} + {(v, B)})).substLabel (Function.update _root_.id v u) =
            ⟨R + {(w, u)} + {(w, u)}, Γ + {(u, A)} + {(u, A)}, Δ + {(u, B)} + {(u, B)}⟩ := by
          ext <;> simp only [LILSeq.substLabel, Multiset.map_add, Multiset.map_singleton,
            LILSeq.map_rels_update hv.1, LILSeq.map_forms_update hv.2.1,
            LILSeq.map_forms_update hvΔ, Prod.map_id, Multiset.map_id', Prod.map_apply, id_eq,
            Function.update_of_ne hvw, Function.update_self]
        rw [heq] at hsub
        exact impR (LILSeq.not_occurs_suc_drop hf) (ih k (by omega) hsub.ctrRel.ctrL)
      · have hf' : ¬ (LILSeq.mk R Γ (t + {x} + {(w, A.imp B)})).occurs u :=
          LILSeq.not_occurs_suc_drop (by
            rwa [show t + {x} + {(w, A.imp B)} + {x} = t + {x} + {x} + {(w, A.imp B)} by ac_rfl])
        exact (impR hf' ((ih k (by omega) (Δ := t + {(u, B)}) (x := x)
          (d₀.castSuc (by ac_rfl))).castSuc (by ac_rfl))).castSuc (by ac_rfl)
    | @orL k _ _ _ _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      exact orL (ih k (by omega) d₁) (ih k (by omega) d₂)
    | @orR k A B w _ _ _ d₀ =>
      obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · have p := inv_orR (Δ := Δ + {(w, A)} + {(w, B)}) (d₀.castSuc (by ac_rfl))
        have c₁ := ih k (by omega) (Δ := Δ + {(w, B)} + {(w, B)}) (x := (w, A))
          (p.castSuc (by ac_rfl))
        exact orR (ih k (by omega) (Δ := Δ + {(w, A)}) (x := (w, B)) (c₁.castSuc (by ac_rfl)))
      · exact (orR (A := A) (B := B) (w := w) (Δ := t + {x})
          ((ih k (by omega) (Δ := t + {(w, A)} + {(w, B)}) (x := x)
            (d₀.castSuc (by ac_rfl))).castSuc (by ac_rfl))).castSuc (by ac_rfl)
    | @andL k _ _ _ _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact andL (ih k (by omega) d₀)
    | @andR k A B w _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, hΔ⟩ := LILSeq.mk.inj hS
      rcases multiset_add_dup_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact andR (ih k (by omega) (inv_andR (Δ := Δ + {(w, A)}) (d₁.castSuc (by ac_rfl))).1)
          (ih k (by omega) (inv_andR (Δ := Δ + {(w, B)}) (d₂.castSuc (by ac_rfl))).2)
      · exact (andR (A := A) (B := B) (w := w) (Δ := t + {x})
          ((ih k (by omega) (Δ := t + {(w, A)}) (x := x) (d₁.castSuc (by ac_rfl))).castSuc
            (by ac_rfl))
          ((ih k (by omega) (Δ := t + {(w, B)}) (x := x) (d₂.castSuc (by ac_rfl))).castSuc
            (by ac_rfl))).castSuc (by ac_rfl)
    | @impL k A B w u _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
      exact impL (A := A) (B := B) (w := w) (u := u) (Δ := Δ + {x}) (ih k (by omega) d₁)
        ((ih k (by omega) (Δ := Δ + {(u, A)}) (x := x) (d₂.castSuc (by ac_rfl))).castSuc
          (by ac_rfl))
    | @ref k w _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact ref w (ih k (by omega) d₀)
    | @tra k w u v _ _ _ d₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact tra w u v (ih k (by omega) d₀)

end Structural
end LILDerivH

namespace LILDeriv

variable {P : Type u} {L : Type v} {R : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)}

/-- Axiom `id` in $\mathsf{L(IL)}$. -/
lemma id (p : P) (w u : L) (R : Multiset (L × L)) (Γ Δ : Multiset (L × IntFormula P)) :
    LILDeriv ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩ := ⟨0, .id p w u R Γ Δ⟩
/-- Axiom `botL` in $\mathsf{L(IL)}$ (`fig:labeled-calculus-Int`, `main_BSL.tex:2494-2497`). -/
lemma botL (w : L) (R : Multiset (L × L)) (Γ Δ : Multiset (L × IntFormula P)) :
    LILDeriv ⟨R, Γ + {(w, .bot)}, Δ⟩ := ⟨0, .botL w R Γ Δ⟩
/-- Rule `impR` in $\mathsf{L(IL)}$. -/
lemma impR {A B : IntFormula P} {w u : L} (hf : ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u)
    (d : LILDeriv ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩) :
    LILDeriv ⟨R, Γ, Δ + {(w, A.imp B)}⟩ := let ⟨n, h⟩ := d; ⟨n + 1, .impR hf h⟩
/-- Rule `orL` in $\mathsf{L(IL)}$. -/
lemma orL {A B : IntFormula P} {w : L} (d₁ : LILDeriv ⟨R, Γ + {(w, A)}, Δ⟩)
    (d₂ : LILDeriv ⟨R, Γ + {(w, B)}, Δ⟩) : LILDeriv ⟨R, Γ + {(w, A.or B)}, Δ⟩ :=
  let ⟨n₁, h₁⟩ := d₁; let ⟨n₂, h₂⟩ := d₂
  ⟨max n₁ n₂ + 1, .orL (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
/-- Rule `orR` in $\mathsf{L(IL)}$. -/
lemma orR {A B : IntFormula P} {w : L} (d : LILDeriv ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩) :
    LILDeriv ⟨R, Γ, Δ + {(w, A.or B)}⟩ := let ⟨n, h⟩ := d; ⟨n + 1, .orR h⟩
/-- Rule `andL` in $\mathsf{L(IL)}$. -/
lemma andL {A B : IntFormula P} {w : L} (d : LILDeriv ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩) :
    LILDeriv ⟨R, Γ + {(w, A.and B)}, Δ⟩ := let ⟨n, h⟩ := d; ⟨n + 1, .andL h⟩
/-- Rule `andR` in $\mathsf{L(IL)}$. -/
lemma andR {A B : IntFormula P} {w : L} (d₁ : LILDeriv ⟨R, Γ, Δ + {(w, A)}⟩)
    (d₂ : LILDeriv ⟨R, Γ, Δ + {(w, B)}⟩) : LILDeriv ⟨R, Γ, Δ + {(w, A.and B)}⟩ :=
  let ⟨n₁, h₁⟩ := d₁; let ⟨n₂, h₂⟩ := d₂
  ⟨max n₁ n₂ + 1, .andR (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
/-- Rule `impL` in $\mathsf{L(IL)}$. -/
lemma impL {A B : IntFormula P} {w u : L}
    (d₁ : LILDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩)
    (d₂ : LILDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩) :
    LILDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ⟩ :=
  let ⟨n₁, h₁⟩ := d₁; let ⟨n₂, h₂⟩ := d₂
  ⟨max n₁ n₂ + 1, .impL (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
/-- Rule `ref` in $\mathsf{L(IL)}$. -/
lemma ref (w : L) (d : LILDeriv ⟨R + {(w, w)}, Γ, Δ⟩) : LILDeriv ⟨R, Γ, Δ⟩ :=
  let ⟨n, h⟩ := d; ⟨n + 1, .ref w h⟩
/-- Rule `tra` in $\mathsf{L(IL)}$. -/
lemma tra (w u v : L) (d : LILDeriv ⟨R + {(w, u)} + {(u, v)} + {(w, v)}, Γ, Δ⟩) :
    LILDeriv ⟨R + {(w, u)} + {(u, v)}, Γ, Δ⟩ := let ⟨n, h⟩ := d; ⟨n + 1, .tra w u v h⟩
/-- Soundness of $\mathsf{L(IL)}$ with respect to intuitionistic Kripke models. -/
theorem sound {W : Type w} [Preorder W] (V : P → UpperSet W) {S : LILSeq P L}
    (d : LILDeriv S) : ∀ ι : L → W, S.Holds V ι := by obtain ⟨_, h⟩ := d; exact h.sound V
/-- Every formula derivable in $\mathsf{L(IL)}$ is intuitionistically valid. -/
theorem sound_formula {A : IntFormula P} {w : L} (d : LILDeriv ⟨0, 0, {(w, A)}⟩) :
    IsIntValid A := fun _ _ _ V x ↦
  let ⟨_, hq, hFq⟩ := d.sound V (fun _ ↦ x) (by simp) (by simp)
  (Prod.mk.inj (Multiset.mem_singleton.mp hq)).2 ▸ hFq
/-- Label substitution $\mathsf{lsub}$ in $\mathsf{L(IL)}$. -/
theorem lsub [Infinite L] {S : LILSeq P L} (d : LILDeriv S) (f : L → L) :
    LILDeriv (S.substLabel f) := d.imp fun _ h ↦ h.lsub f
/-- Relational weakening in $\mathsf{L(IL)}$. -/
theorem wkRel [Infinite L] (d : LILDeriv ⟨R, Γ, Δ⟩) (e : L × L) :
    LILDeriv ⟨R + {e}, Γ, Δ⟩ := d.imp fun _ h ↦ h.wkRel e
/-- Left weakening in $\mathsf{L(IL)}$. -/
theorem wkL [Infinite L] (d : LILDeriv ⟨R, Γ, Δ⟩) (x : L × IntFormula P) :
    LILDeriv ⟨R, Γ + {x}, Δ⟩ := d.imp fun _ h ↦ h.wkL x
/-- Right weakening in $\mathsf{L(IL)}$. -/
theorem wkR [Infinite L] (d : LILDeriv ⟨R, Γ, Δ⟩) (x : L × IntFormula P) :
    LILDeriv ⟨R, Γ, Δ + {x}⟩ := d.imp fun _ h ↦ h.wkR x
/-- Multiset left weakening in $\mathsf{L(IL)}$. -/
theorem wkLMultiset [Infinite L] (d : LILDeriv ⟨R, Γ, Δ⟩) (Θ : Multiset (L × IntFormula P)) :
    LILDeriv ⟨R, Γ + Θ, Δ⟩ := d.imp fun _ h ↦ h.wkLMultiset Θ
/-- Multiset right weakening in $\mathsf{L(IL)}$. -/
theorem wkRMultiset [Infinite L] (d : LILDeriv ⟨R, Γ, Δ⟩) (Θ : Multiset (L × IntFormula P)) :
    LILDeriv ⟨R, Γ, Δ + Θ⟩ := d.imp fun _ h ↦ h.wkRMultiset Θ
/-- Relational contraction in $\mathsf{L(IL)}$. -/
theorem ctrRel {e : L × L} (d : LILDeriv ⟨R + {e} + {e}, Γ, Δ⟩) :
    LILDeriv ⟨R + {e}, Γ, Δ⟩ := d.imp fun _ h ↦ h.ctrRel
/-- Left contraction in $\mathsf{L(IL)}$. -/
theorem ctrL {x : L × IntFormula P} (d : LILDeriv ⟨R, Γ + {x} + {x}, Δ⟩) :
    LILDeriv ⟨R, Γ + {x}, Δ⟩ := d.imp fun _ h ↦ h.ctrL
/-- Right contraction in $\mathsf{L(IL)}$. -/
theorem ctrR [Infinite L] {x : L × IntFormula P} (d : LILDeriv ⟨R, Γ, Δ + {x} + {x}⟩) :
    LILDeriv ⟨R, Γ, Δ + {x}⟩ := d.imp fun _ h ↦ h.ctrR
private lemma castRels {R₁ R₂ : Multiset (L × L)} (h : R₁ = R₂) (d : LILDeriv ⟨R₁, Γ, Δ⟩) :
    LILDeriv ⟨R₂, Γ, Δ⟩ := h ▸ d
private lemma castAnt {Γ₁ Γ₂ : Multiset (L × IntFormula P)} (h : Γ₁ = Γ₂)
    (d : LILDeriv ⟨R, Γ₁, Δ⟩) : LILDeriv ⟨R, Γ₂, Δ⟩ := h ▸ d
private lemma castSuc {Δ₁ Δ₂ : Multiset (L × IntFormula P)} (h : Δ₁ = Δ₂)
    (d : LILDeriv ⟨R, Γ, Δ₁⟩) : LILDeriv ⟨R, Γ, Δ₂⟩ := h ▸ d

private theorem lift_var_or_imp [Infinite L] {A : IntFormula P}
    (hA : (∃ p, A = .var p) ∨ ∃ B C : IntFormula P, A = B.imp C) {w u : L} {n : ℕ}
    (d : LILDerivH n ⟨R + {(w, u)}, Γ + {(w, A)} + {(u, A)}, Δ⟩) :
    LILDeriv ⟨R + {(w, u)}, Γ + {(w, A)}, Δ⟩ := by
  generalize hS : LILSeq.mk (R + {(w, u)}) (Γ + {(w, A)} + {(u, A)}) Δ = S at d
  induction d generalizing R Γ Δ with
  | id q x y R₀ _ Δ₀ =>
    obtain ⟨hR, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_two_eq hΓ with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rcases multiset_add_singleton_eq hR with ⟨hEdge, rfl⟩ | ⟨tR, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEdge; exact id q w w R Γ Δ₀
      · exact (tra w u y (R := tR) ((id q w y (tR + {(w, u)} + {(u, y)}) Γ Δ₀).castRels
          (by ac_rfl))).castRels (by ac_rfl)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact (id q w y R₀ Γ Δ₀).castRels hR.symm
    · exact ((id q x y R₀ (t + {(w, A)}) Δ₀).castRels hR.symm).castAnt (by ac_rfl)
  | botL x _ _ _ =>
    obtain ⟨_, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_two_eq hΓ with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · rcases hA with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases (Prod.mk.inj hEq).2
    · rcases hA with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases (Prod.mk.inj hEq).2
    · exact (botL x _ (t + {(w, A)}) Δ).castAnt (by ac_rfl)
  | @impR _ C D x v _ _ Δ₀ hf _ ih =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    exact impR (LILSeq.not_occurs_ant_drop hf) (((ih (R := R + {(x, v)}) (Γ := Γ + {(v, C)})
      (Δ := Δ₀ + {(v, D)}) (LILSeq.ext (by ac_rfl) (by ac_rfl) rfl)).castRels (by ac_rfl)).castAnt
      (by ac_rfl))
  | @orL _ C D x _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_two_eq hΓ with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · rcases hA with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases (Prod.mk.inj hEq).2
    · rcases hA with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases (Prod.mk.inj hEq).2
    · exact (orL (A := C) (B := D) (w := x) (Γ := t + {(w, A)})
        ((ih₁ (R := R) (Γ := t + {(x, C)}) (Δ := Δ) (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt
          (by ac_rfl))
        ((ih₂ (R := R) (Γ := t + {(x, D)}) (Δ := Δ) (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt
          (by ac_rfl))).castAnt (by ac_rfl)
  | orR _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact orR (ih rfl)
  | @andL _ C D x _ _ _ _ ih =>
    obtain ⟨rfl, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_two_eq hΓ with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨t, rfl, rfl⟩
    · rcases hA with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases (Prod.mk.inj hEq).2
    · rcases hA with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases (Prod.mk.inj hEq).2
    · exact (andL (A := C) (B := D) (w := x) (Γ := t + {(w, A)})
        ((ih (R := R) (Γ := t + {(x, C)} + {(x, D)}) (Δ := Δ)
          (LILSeq.ext rfl (by ac_rfl) rfl)).castAnt (by ac_rfl))).castAnt (by ac_rfl)
  | andR _ _ ih₁ ih₂ => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact andR (ih₁ rfl) (ih₂ rfl)
  | @impL _ C D x y R₀ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨hR, hΓ, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_two_eq hΓ with ⟨hEq, hΓ₁⟩ | ⟨hEq, hΓ₁⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have e₁ : LILDeriv ⟨R + {(w, u)}, Γ + {(w, C.imp D)} + {(y, D)}, Δ⟩ :=
        (ih₁ (R := R) (Γ := Γ + {(y, D)}) (Δ := Δ)
          (LILSeq.ext hR (by rw [← hΓ₁]; ac_rfl) rfl)).castAnt (by ac_rfl)
      have e₂ : LILDeriv ⟨R + {(w, u)}, Γ + {(w, C.imp D)}, Δ + {(y, C)}⟩ :=
        ih₂ (R := R) (Γ := Γ) (Δ := Δ + {(y, C)}) (LILSeq.ext hR (by rw [← hΓ₁]) rfl)
      rcases multiset_add_singleton_eq hR with ⟨hEdge, rfl⟩ | ⟨tR, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEdge; exact impL e₁ e₂
      · exact (tra w u y (R := tR) (impL (A := C) (B := D) (w := w) (u := y)
          (R := tR + {(w, u)} + {(u, y)}) ((e₁.wkRel (w, y)).castRels (by ac_rfl))
          ((e₂.wkRel (w, y)).castRels (by ac_rfl)))).castRels (by ac_rfl)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have e₁ : LILDeriv ⟨R + {(w, u)}, Γ + {(w, C.imp D)} + {(y, D)}, Δ⟩ :=
        (ih₁ (R := R) (Γ := Γ + {(y, D)}) (Δ := Δ)
          (LILSeq.ext hR (by rw [← hΓ₁]; ac_rfl) rfl)).castAnt (by ac_rfl)
      have e₂ : LILDeriv ⟨R + {(w, u)}, Γ + {(w, C.imp D)}, Δ + {(y, C)}⟩ :=
        ih₂ (R := R) (Γ := Γ) (Δ := Δ + {(y, C)}) (LILSeq.ext hR (by rw [← hΓ₁]; ac_rfl) rfl)
      exact (impL (A := C) (B := D) (w := w) (u := y) (R := R₀) (Γ := Γ)
        (e₁.castRels hR) (e₂.castRels hR)).castRels hR.symm
    · exact ((impL (A := C) (B := D) (w := x) (u := y) (R := R₀) (Γ := t + {(w, A)})
        (((ih₁ (R := R) (Γ := t + {(x, C.imp D)} + {(y, D)}) (Δ := Δ)
          (LILSeq.ext hR (by ac_rfl) rfl)).castRels hR).castAnt (by ac_rfl))
        (((ih₂ (R := R) (Γ := t + {(x, C.imp D)}) (Δ := Δ + {(y, C)})
          (LILSeq.ext hR (by ac_rfl) rfl)).castRels hR).castAnt (by ac_rfl))
        ).castRels hR.symm).castAnt (by ac_rfl)
  | ref x _ ih =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    exact ref x ((ih (R := R + {(x, x)}) (Γ := Γ) (Δ := Δ)
      (LILSeq.ext (by ac_rfl) rfl rfl)).castRels (by ac_rfl))
  | @tra _ x y z R₀ _ _ _ ih =>
    obtain ⟨hR, rfl, rfl⟩ := LILSeq.mk.inj hS
    have hR' : R + {(x, z)} + {(w, u)} = R₀ + {(x, y)} + {(y, z)} + {(x, z)} := by
      rw [add_right_comm, hR]
    exact (tra x y z (R := R₀) ((ih (R := R + {(x, z)}) (Γ := Γ) (Δ := Δ)
      (LILSeq.ext hR' rfl rfl)).castRels hR')).castRels hR.symm

/-- Admissibility of monotonicity lifting $\mathsf{lift}$ (Figure `fig:lab-struc-rules`):
from $\mathcal{R}, w \leq u, \Gamma, w : A, u : A \Rightarrow \Delta$, derive
$\mathcal{R}, w \leq u, \Gamma, w : A \Rightarrow \Delta$. -/
theorem lift [Infinite L] (A : IntFormula P) {w u : L}
    (d : LILDeriv ⟨R + {(w, u)}, Γ + {(w, A)} + {(u, A)}, Δ⟩) :
    LILDeriv ⟨R + {(w, u)}, Γ + {(w, A)}, Δ⟩ := by
  induction A generalizing R Γ Δ with
  | var p => obtain ⟨_, h⟩ := d; exact lift_var_or_imp (Or.inl ⟨p, rfl⟩) h
  | bot => exact botL w _ Γ Δ
  | and A B ihA ihB =>
    obtain ⟨n, h⟩ := d
    have h₂ := (LILDerivH.inv_andL (w := w) (A := A) (B := B) (Γ := Γ + {(u, A)} + {(u, B)})
      (h.inv_andL.castAnt (by ac_rfl))).castAnt (by ac_rfl)
    exact andL ((ihB (Γ := Γ + {(w, A)})
      ((ihA (Γ := Γ + {(w, B)} + {(u, B)}) ⟨n, h₂.castAnt (by ac_rfl)⟩).castAnt (by ac_rfl))
      ).castAnt (by ac_rfl))
  | or A B ihA ihB =>
    obtain ⟨n, h⟩ := d
    have p := LILDerivH.inv_orL (w := w) (A := A) (B := B) (Γ := Γ + {(u, A.or B)})
      (h.castAnt (by ac_rfl))
    exact orL
      (ihA ⟨n, (LILDerivH.inv_orL (w := u) (A := A) (B := B) (Γ := Γ + {(w, A)})
        (p.1.castAnt (by ac_rfl))).1⟩)
      (ihB ⟨n, (LILDerivH.inv_orL (w := u) (A := A) (B := B) (Γ := Γ + {(w, B)})
        (p.2.castAnt (by ac_rfl))).2⟩)
  | imp A B _ _ => obtain ⟨_, h⟩ := d; exact lift_var_or_imp (Or.inr ⟨A, B, rfl⟩) h

/-- Multiset monotonicity lifting: eliminate all lifted copies $u : \Theta$ when $w \leq u$ and
$w : \Theta$ are present. -/
theorem liftMultiset [Infinite L] (Θ : Multiset (IntFormula P)) {w u : L}
    (d : LILDeriv ⟨R + {(w, u)}, Γ + Θ.map (w, ·) + Θ.map (u, ·), Δ⟩) :
    LILDeriv ⟨R + {(w, u)}, Γ + Θ.map (w, ·), Δ⟩ := by
  induction Θ using Multiset.induction_on generalizing Γ with
  | empty => simpa using d
  | cons A Θ ih =>
    have h₁ := d.castAnt (by rw [Multiset.map_cons, Multiset.map_cons, ← Multiset.singleton_add,
      ← Multiset.singleton_add])
    have h₂ := lift A (Γ := Γ + Θ.map (w, ·) + Θ.map (u, ·)) (h₁.castAnt (by ac_rfl))
    exact (ih (Γ := Γ + {(w, A)}) (h₂.castAnt (by ac_rfl))).castAnt
      (by rw [Multiset.map_cons, ← Multiset.singleton_add, add_assoc])
end LILDeriv
/-- Theorem `thm:seq-to-lab-k` (`main_BSL.tex:2581-2687`): every derivation of $\Gamma \Rightarrow
\Delta$ in $\mathsf{S(IL)}$ translates step-wise into a derivation of
$w : \Gamma \Rightarrow w : \Delta$ in $\mathsf{L(IL)}$. -/
theorem SILDeriv.toLILDeriv {P : Type u} {L : Type v} [Infinite L] (w : L) {s : SILSeq P}
    (d : SILDeriv s) : LILDeriv (LILSeq.embed w s) := by
  obtain ⟨_, h⟩ := d
  induction h with
  | id p Γ Δ =>
    simpa [LILSeq.embed] using LILDeriv.ref w (LILDeriv.id p w w 0 (Γ.map (w, ·)) (Δ.map (w, ·)))
  | botL Γ Δ => simpa [LILSeq.embed] using LILDeriv.botL w 0 (Γ.map (w, ·)) (Δ.map (w, ·))
  | orL _ _ ih₁ ih₂ =>
    simpa [LILSeq.embed] using
      LILDeriv.orL (by simpa [LILSeq.embed] using ih₁) (by simpa [LILSeq.embed] using ih₂)
  | orR _ ih => simpa [LILSeq.embed] using LILDeriv.orR (by simpa [LILSeq.embed] using ih)
  | andL _ ih => simpa [LILSeq.embed] using LILDeriv.andL (by simpa [LILSeq.embed] using ih)
  | andR _ _ ih₁ ih₂ =>
    simpa [LILSeq.embed] using
      LILDeriv.andR (by simpa [LILSeq.embed] using ih₁) (by simpa [LILSeq.embed] using ih₂)
  | @impR _ A B Γ Δ _ ih =>
    obtain ⟨u, _, huw⟩ := LILSeq.exists_fresh (LILSeq.embed (P := P) w (Γ, Δ)) [w]
    have hne : u ≠ w := by simpa using huw
    have h₁ : LILDeriv ⟨0, Γ.map (u, ·) + {(u, A)}, {(u, B)}⟩ := by
      simpa [LILSeq.embed, LILSeq.substLabel, Multiset.map_map, Function.comp_def] using
        ih.lsub (fun _ ↦ u)
    have h₂ : LILDeriv ⟨{(w, u)}, Γ.map (w, ·) + Γ.map (u, ·) + {(u, A)}, {(u, B)}⟩ :=
      ((h₁.wkRel (w, u)).wkLMultiset (Γ.map (w, ·))).castRels (zero_add _) |>.castAnt (by ac_rfl)
    have h₃ : LILDeriv ⟨{(w, u)}, Γ.map (w, ·) + {(u, A)}, {(u, B)}⟩ :=
      (LILDeriv.liftMultiset Γ (R := 0) (Γ := {(u, A)})
        (h₂.castRels (zero_add _).symm |>.castAnt (by ac_rfl))).castRels (zero_add _) |>.castAnt
        (by ac_rfl)
    have hf : ¬ (LILSeq.mk 0 (Γ.map (w, ·)) ({(w, A.imp B)})).occurs u := by
      simp [LILSeq.occurs, hne.symm]
    have h₄ : LILDeriv ⟨0, Γ.map (w, ·), {(w, A.imp B)}⟩ := by
      simpa using LILDeriv.impR (R := 0) (Γ := Γ.map (w, ·)) (Δ := 0) (by simpa using hf)
        (h₃.castRels (zero_add _).symm |>.castSuc (zero_add _).symm)
    simpa [LILSeq.embed] using (h₄.wkRMultiset (Δ.map (w, ·))).castSuc (add_comm _ _)
  | @impL _ A B Γ Δ _ _ ih₁ ih₂ =>
    have h : LILDeriv ⟨{(w, w)}, Γ.map (w, ·) + {(w, A.imp B)}, Δ.map (w, ·)⟩ :=
      (LILDeriv.impL (R := 0) (Γ := Γ.map (w, ·)) (Δ := Δ.map (w, ·))
        (by simpa [LILSeq.embed] using (ih₁.wkRel (w, w)).castRels (zero_add _))
        (by simpa [LILSeq.embed] using (ih₂.wkRel (w, w)).castRels (zero_add _))).castRels
        (zero_add _)
    simpa [LILSeq.embed] using LILDeriv.ref w (h.castRels (zero_add _).symm)
end LabeledSequents
/-! ### Section 3.4: Directed Paths, Extended Calculus, and Refinement `L'(IL)` -/
section RefinedLabeledCalculus
variable {P : Type u} {L : Type v}
/-- Definition `def:directed-path` (`main_BSL.tex:2727-2728`): directed path
$w \rightsquigarrow_{\mathcal{R}} u$ along relational atoms in `R`. -/
@[expose] def DirectedPath (R : Multiset (L × L)) (w u : L) : Prop :=
  Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R) w u
namespace DirectedPath
/-- Every label has a directed path to itself. -/
lemma refl (R : Multiset (L × L)) (w : L) : DirectedPath R w w := Relation.ReflTransGen.refl
/-- A single edge `(w, u) ∈ R` yields a directed path from `w` to `u`. -/
lemma single {R : Multiset (L × L)} {w u : L} (h : (w, u) ∈ R) : DirectedPath R w u :=
  Relation.ReflTransGen.single h
/-- Transitivity of directed paths. -/
lemma trans {R : Multiset (L × L)} {w u v : L} (h₁ : DirectedPath R w u)
    (h₂ : DirectedPath R u v) : DirectedPath R w v := Relation.ReflTransGen.trans h₁ h₂
/-- Monotonicity of directed paths under adding relational atoms. -/
lemma mono {R₁ R₂ : Multiset (L × L)} (hsub : ∀ e, e ∈ R₁ → e ∈ R₂) {w u : L}
    (h : DirectedPath R₁ w u) : DirectedPath R₂ w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (DirectedPath.single (hsub _ hstep))
/-- Removing a self-loop `(a, a)` preserves directed paths. -/
lemma elim_refl {R : Multiset (L × L)} {a w u : L} (h : DirectedPath (R + {(a, a)}) w u) :
    DirectedPath R w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases Multiset.mem_add.mp hstep with hstep | hstep
    · exact ih.trans (DirectedPath.single hstep)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp hstep); exact ih
/-- Removing a transitive shortcut `(a, c)` preserves directed paths when `(a, b), (b, c) ∈ R`. -/
lemma elim_trans {R : Multiset (L × L)} {a b c w u : L}
    (h : DirectedPath (R + {(a, b)} + {(b, c)} + {(a, c)}) w u) :
    DirectedPath (R + {(a, b)} + {(b, c)}) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases Multiset.mem_add.mp hstep with hstep | hstep
    · exact ih.trans (DirectedPath.single hstep)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp hstep)
      exact ih.trans ((DirectedPath.single (u := b) (by simp)).trans
        (DirectedPath.single (w := b) (by simp)))
end DirectedPath

/-- Extended labeled calculus $\mathsf{L(IL)} + \{\mathsf{r}_{\mathsf{id}},
\mathsf{p}_{\supset_l}\}$ (Figure `fig:propagation-rules-lab-int`,
`main_BSL.tex:2734-2758`). -/
inductive LILExtDeriv {P : Type u} {L : Type v} : LILSeq P L → Prop where
  /-- Standard $\mathsf{id}$. -/
  | id (p : P) (w u : L) (R Γ Δ) :
      LILExtDeriv ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩
  /-- Reachability axiom $\mathsf{r}_{\mathsf{id}}$. -/
  | rId (p : P) (w u : L) (R Γ Δ) :
      DirectedPath R w u → LILExtDeriv ⟨R, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩
  /-- Falsum left. -/
  | botL (w : L) (R Γ Δ) : LILExtDeriv ⟨R, Γ + {(w, .bot)}, Δ⟩
  /-- Implication right with fresh label `u`. -/
  | impR {A B : IntFormula P} {w u : L} {R Γ Δ} :
      ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u →
      LILExtDeriv ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ →
      LILExtDeriv ⟨R, Γ, Δ + {(w, A.imp B)}⟩
  /-- Disjunction left. -/
  | orL {A B : IntFormula P} {w : L} {R Γ Δ} : LILExtDeriv ⟨R, Γ + {(w, A)}, Δ⟩ →
      LILExtDeriv ⟨R, Γ + {(w, B)}, Δ⟩ → LILExtDeriv ⟨R, Γ + {(w, A.or B)}, Δ⟩
  /-- Disjunction right. -/
  | orR {A B : IntFormula P} {w : L} {R Γ Δ} :
      LILExtDeriv ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩ → LILExtDeriv ⟨R, Γ, Δ + {(w, A.or B)}⟩
  /-- Conjunction left. -/
  | andL {A B : IntFormula P} {w : L} {R Γ Δ} :
      LILExtDeriv ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩ → LILExtDeriv ⟨R, Γ + {(w, A.and B)}, Δ⟩
  /-- Conjunction right. -/
  | andR {A B : IntFormula P} {w : L} {R Γ Δ} : LILExtDeriv ⟨R, Γ, Δ + {(w, A)}⟩ →
      LILExtDeriv ⟨R, Γ, Δ + {(w, B)}⟩ → LILExtDeriv ⟨R, Γ, Δ + {(w, A.and B)}⟩
  /-- Standard implication left. -/
  | impL {A B : IntFormula P} {w u : L} {R Γ Δ} :
      LILExtDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩ →
      LILExtDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩ →
      LILExtDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ⟩
  /-- Propagation rule $\mathsf{p}_{\supset_l}$. -/
  | pImpL {A B : IntFormula P} {w u : L} {R Γ Δ} : DirectedPath R w u →
      LILExtDeriv ⟨R, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩ →
      LILExtDeriv ⟨R, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩ → LILExtDeriv ⟨R, Γ + {(w, A.imp B)}, Δ⟩
  /-- Reflexivity rule $\mathsf{ref}$. -/
  | ref (w : L) {R Γ Δ} : LILExtDeriv ⟨R + {(w, w)}, Γ, Δ⟩ → LILExtDeriv ⟨R, Γ, Δ⟩
  /-- Transitivity rule $\mathsf{tra}$. -/
  | tra (w u v : L) {R Γ Δ} : LILExtDeriv ⟨R + {(w, u)} + {(u, v)} + {(w, v)}, Γ, Δ⟩ →
      LILExtDeriv ⟨R + {(w, u)} + {(u, v)}, Γ, Δ⟩

/-- Type-valued derivation trees in the refined labeled calculus
$\mathsf{L'(IL)} = \mathsf{L(IL)} + \{\mathsf{r}_{\mathsf{id}}, \mathsf{p}_{\supset_l}\} -
\{\mathsf{ref}, \mathsf{tra}\}$ (`main_BSL.tex:2885`), supporting derivation-tree invariants. -/
inductive LILPrimeDeriv {P : Type u} {L : Type v} : LILSeq P L → Type (max u v) where
  /-- Standard $\mathsf{id}$. -/
  | id (p : P) (w u : L) (R Γ Δ) :
      LILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩
  /-- Reachability axiom $\mathsf{r}_{\mathsf{id}}$. -/
  | rId (p : P) (w u : L) (R Γ Δ) :
      DirectedPath R w u → LILPrimeDeriv ⟨R, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩
  /-- Falsum left. -/
  | botL (w : L) (R Γ Δ) : LILPrimeDeriv ⟨R, Γ + {(w, .bot)}, Δ⟩
  /-- Implication right with fresh label `u`. -/
  | impR {A B : IntFormula P} {w u : L} {R Γ Δ} :
      ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u →
      LILPrimeDeriv ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ →
      LILPrimeDeriv ⟨R, Γ, Δ + {(w, A.imp B)}⟩
  /-- Disjunction left. -/
  | orL {A B : IntFormula P} {w : L} {R Γ Δ} : LILPrimeDeriv ⟨R, Γ + {(w, A)}, Δ⟩ →
      LILPrimeDeriv ⟨R, Γ + {(w, B)}, Δ⟩ → LILPrimeDeriv ⟨R, Γ + {(w, A.or B)}, Δ⟩
  /-- Disjunction right. -/
  | orR {A B : IntFormula P} {w : L} {R Γ Δ} :
      LILPrimeDeriv ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩ → LILPrimeDeriv ⟨R, Γ, Δ + {(w, A.or B)}⟩
  /-- Conjunction left. -/
  | andL {A B : IntFormula P} {w : L} {R Γ Δ} :
      LILPrimeDeriv ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩ → LILPrimeDeriv ⟨R, Γ + {(w, A.and B)}, Δ⟩
  /-- Conjunction right. -/
  | andR {A B : IntFormula P} {w : L} {R Γ Δ} : LILPrimeDeriv ⟨R, Γ, Δ + {(w, A)}⟩ →
      LILPrimeDeriv ⟨R, Γ, Δ + {(w, B)}⟩ → LILPrimeDeriv ⟨R, Γ, Δ + {(w, A.and B)}⟩
  /-- Standard implication left. -/
  | impL {A B : IntFormula P} {w u : L} {R Γ Δ} :
      LILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩ →
      LILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩ →
      LILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ⟩
  /-- Propagation rule $\mathsf{p}_{\supset_l}$. -/
  | pImpL {A B : IntFormula P} {w u : L} {R Γ Δ} : DirectedPath R w u →
      LILPrimeDeriv ⟨R, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩ →
      LILPrimeDeriv ⟨R, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩ → LILPrimeDeriv ⟨R, Γ + {(w, A.imp B)}, Δ⟩

/-- Embed any `LILDeriv` into the extended calculus `LILExtDeriv`. -/
theorem LILDeriv.toLILExtDeriv {S : LILSeq P L} (d : LILDeriv S) : LILExtDeriv S := by
  obtain ⟨_, h⟩ := d
  induction h with
  | id p w u R Γ Δ => exact .id p w u R Γ Δ
  | botL w R Γ Δ => exact .botL w R Γ Δ
  | impR hf _ ih => exact .impR hf ih
  | orL _ _ ih₁ ih₂ => exact .orL ih₁ ih₂ | orR _ ih => exact .orR ih | andL _ ih => exact .andL ih
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂ | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | ref w _ ih => exact .ref w ih | tra w u v _ ih => exact .tra w u v ih

namespace LILPrimeDeriv
variable {R : Multiset (L × L)} {Γ Δ : Multiset (L × IntFormula P)}
private def castRels {R₁ R₂ : Multiset (L × L)} (h : R₁ = R₂) (d : LILPrimeDeriv ⟨R₁, Γ, Δ⟩) :
    LILPrimeDeriv ⟨R₂, Γ, Δ⟩ := h ▸ d
private lemma nonempty_map2 {α β γ : Type*} (f : α → β → γ) :
    Nonempty α → Nonempty β → Nonempty γ | ⟨a⟩, ⟨b⟩ => ⟨f a b⟩
/-- Eliminability of $\mathsf{ref}$ in $\mathsf{L'(IL)}$ (Lemma `lem:refine-labeled-int`). -/
theorem elimRef (a : L) (d : LILPrimeDeriv ⟨R + {(a, a)}, Γ, Δ⟩) :
    Nonempty (LILPrimeDeriv ⟨R, Γ, Δ⟩) := by
  generalize hS : LILSeq.mk (R + {(a, a)}) Γ Δ = S at d
  induction d generalizing R Γ Δ with
  | id p w u _ Γ₀ Δ₀ =>
    obtain ⟨hR, rfl, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hR with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨.rId p a a R Γ₀ Δ₀ (.refl R a)⟩
    · exact ⟨.id p w u t Γ₀ Δ₀⟩
  | rId p w u _ Γ₀ Δ₀ hp =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact ⟨.rId p w u R Γ₀ Δ₀ hp.elim_refl⟩
  | botL w _ Γ₀ _ => obtain ⟨_, rfl, rfl⟩ := LILSeq.mk.inj hS; exact ⟨.botL w R Γ₀ Δ⟩
  | @impR A B w u _ _ Δ₀ hf _ ih =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    exact (ih (R := R + {(w, u)}) (Γ := Γ + {(u, A)}) (Δ := Δ₀ + {(u, B)})
      (LILSeq.ext (by ac_rfl) rfl rfl)).map (.impR (LILSeq.not_occurs_rel_drop hf))
  | orL _ _ i₁ i₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact nonempty_map2 .orL (i₁ rfl) (i₂ rfl)
  | orR _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact (ih rfl).map .orR
  | andL _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact (ih rfl).map .andL
  | andR _ _ i₁ i₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact nonempty_map2 .andR (i₁ rfl) (i₂ rfl)
  | @impL A B w u _ Γ₀ _ _ _ ih₁ ih₂ =>
    obtain ⟨hR, rfl, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hR with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact nonempty_map2 (.pImpL (.refl R a)) (ih₁ rfl) (ih₂ rfl)
    · exact nonempty_map2 .impL
        (ih₁ (R := t + {(w, u)}) (Γ := Γ₀ + {(w, A.imp B)} + {(u, B)}) (Δ := Δ)
          (LILSeq.ext (by ac_rfl) rfl rfl))
        (ih₂ (R := t + {(w, u)}) (Γ := Γ₀ + {(w, A.imp B)}) (Δ := Δ + {(u, A)})
          (LILSeq.ext (by ac_rfl) rfl rfl))
  | pImpL hp _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    exact nonempty_map2 (.pImpL hp.elim_refl) (ih₁ rfl) (ih₂ rfl)
/-- Eliminability of $\mathsf{tra}$ in $\mathsf{L'(IL)}$ (Lemma `lem:refine-labeled-int`). -/
theorem elimTra (a b c : L) (d : LILPrimeDeriv ⟨R + {(a, b)} + {(b, c)} + {(a, c)}, Γ, Δ⟩) :
    Nonempty (LILPrimeDeriv ⟨R + {(a, b)} + {(b, c)}, Γ, Δ⟩) := by
  generalize hS : LILSeq.mk (R + {(a, b)} + {(b, c)} + {(a, c)}) Γ Δ = S at d
  induction d generalizing R Γ Δ with
  | id p w u _ Γ₀ Δ₀ =>
    obtain ⟨hR, rfl, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hR with ⟨hEq, _⟩ | ⟨t, ht, _⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨.rId p a c (R + {(a, b)} + {(b, c)}) Γ₀ Δ₀
        ((DirectedPath.single (u := b) (by simp)).trans (DirectedPath.single (w := b) (by simp)))⟩
    · exact ⟨(LILPrimeDeriv.id p w u t Γ₀ Δ₀).castRels ht.symm⟩
  | rId p w u _ Γ₀ Δ₀ hp =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    exact ⟨.rId p w u (R + {(a, b)} + {(b, c)}) Γ₀ Δ₀ hp.elim_trans⟩
  | botL w _ Γ₀ _ =>
    obtain ⟨_, rfl, rfl⟩ := LILSeq.mk.inj hS; exact ⟨.botL w (R + {(a, b)} + {(b, c)}) Γ₀ Δ⟩
  | @impR A B w u _ _ Δ₀ hf _ ih =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    exact (ih (R := R + {(w, u)}) (Γ := Γ + {(u, A)}) (Δ := Δ₀ + {(u, B)})
      (LILSeq.ext (by ac_rfl) rfl rfl)).map fun d' ↦
        .impR (LILSeq.not_occurs_rel_drop hf) (d'.castRels (by ac_rfl))
  | orL _ _ i₁ i₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact nonempty_map2 .orL (i₁ rfl) (i₂ rfl)
  | orR _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact (ih rfl).map .orR
  | andL _ ih => obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact (ih rfl).map .andL
  | andR _ _ i₁ i₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS; exact nonempty_map2 .andR (i₁ rfl) (i₂ rfl)
  | @impL A B w u _ Γ₀ _ _ _ ih₁ ih₂ =>
    obtain ⟨hR, rfl, rfl⟩ := LILSeq.mk.inj hS
    rcases multiset_add_singleton_eq hR with ⟨hEq, _⟩ | ⟨t, ht, _⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have habc : DirectedPath (R + {(a, b)} + {(b, c)}) a c :=
        (DirectedPath.single (u := b) (by simp)).trans (DirectedPath.single (w := b) (by simp))
      exact nonempty_map2 (.pImpL habc)
        (ih₁ (R := R) (Γ := Γ₀ + {(a, A.imp B)} + {(c, B)}) (Δ := Δ) (LILSeq.ext hR rfl rfl))
        (ih₂ (R := R) (Γ := Γ₀ + {(a, A.imp B)}) (Δ := Δ + {(c, A)}) (LILSeq.ext hR rfl rfl))
    · exact nonempty_map2
        (fun e₁ e₂ ↦ (LILPrimeDeriv.impL (e₁.castRels ht) (e₂.castRels ht)).castRels ht.symm)
        (ih₁ (R := R) (Γ := Γ₀ + {(w, A.imp B)} + {(u, B)}) (Δ := Δ) (LILSeq.ext hR rfl rfl))
        (ih₂ (R := R) (Γ := Γ₀ + {(w, A.imp B)}) (Δ := Δ + {(u, A)}) (LILSeq.ext hR rfl rfl))
  | pImpL hp _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl, rfl⟩ := LILSeq.mk.inj hS
    exact nonempty_map2 (.pImpL hp.elim_trans) (ih₁ rfl) (ih₂ rfl)
end LILPrimeDeriv

/-- Lemma `lem:refine-labeled-int` (`main_BSL.tex:2760-2883`): $\mathsf{ref}$ and $\mathsf{tra}$
are eliminable from $\mathsf{L(IL)} + \{\mathsf{r}_{\mathsf{id}}, \mathsf{p}_{\supset_l}\}$. -/
theorem LILExtDeriv.toLILPrimeDeriv {S : LILSeq P L} (d : LILExtDeriv S) :
    Nonempty (LILPrimeDeriv S) := by
  induction d with
  | id p w u R Γ Δ => exact ⟨.id p w u R Γ Δ⟩ | rId p w u R Γ Δ hp => exact ⟨.rId p w u R Γ Δ hp⟩
  | botL w R Γ Δ => exact ⟨.botL w R Γ Δ⟩ | impR hf _ ih => exact ih.map (.impR hf)
  | orL _ _ ih₁ ih₂ => exact LILPrimeDeriv.nonempty_map2 .orL ih₁ ih₂
  | orR _ ih => exact ih.map .orR | andL _ ih => exact ih.map .andL
  | andR _ _ ih₁ ih₂ => exact LILPrimeDeriv.nonempty_map2 .andR ih₁ ih₂
  | impL _ _ ih₁ ih₂ => exact LILPrimeDeriv.nonempty_map2 .impL ih₁ ih₂
  | pImpL hp _ _ ih₁ ih₂ => exact LILPrimeDeriv.nonempty_map2 (.pImpL hp) ih₁ ih₂
  | ref w _ ih => exact ih.elim fun e ↦ e.elimRef w
  | tra w u v _ ih => exact ih.elim fun e ↦ e.elimTra w u v
/-- Every derivation in $\mathsf{L(IL)}$ refines to a `ref`/`tra`-free derivation in
$\mathsf{L'(IL)}$. -/
theorem LILDeriv.toLILPrimeDeriv {S : LILSeq P L} (d : LILDeriv S) :
    Nonempty (LILPrimeDeriv S) := d.toLILExtDeriv.toLILPrimeDeriv
end RefinedLabeledCalculus
/-! ### Earlier-Draft $(\bot_l)$ Variant with Extraneous $w \leq u$ -/
section DraftBotLVariant
variable {P : Type u} {L : Type v}
/-- Earlier-draft $\mathsf{L(IL)}$ variant (already corrected in `main_BSL.tex`,
`arXiv:2312.03426v2`, `fig:labeled-calculus-Int`, lines 2494–2497), where $(\bot_l)$ required an
auxiliary relational atom $w \leq u$. -/
inductive DraftLILDeriv {P : Type u} {L : Type v} : LILSeq P L → Prop where
  | id (p : P) (w u : L) (R Γ Δ) :
      DraftLILDeriv ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩
  | botL (w u : L) (R Γ Δ) : DraftLILDeriv ⟨R + {(w, u)}, Γ + {(w, .bot)}, Δ⟩
  | impR {A B : IntFormula P} {w u : L} {R Γ Δ} :
      ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u →
      DraftLILDeriv ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ →
      DraftLILDeriv ⟨R, Γ, Δ + {(w, A.imp B)}⟩
  | orL {A B : IntFormula P} {w : L} {R Γ Δ} : DraftLILDeriv ⟨R, Γ + {(w, A)}, Δ⟩ →
      DraftLILDeriv ⟨R, Γ + {(w, B)}, Δ⟩ → DraftLILDeriv ⟨R, Γ + {(w, A.or B)}, Δ⟩
  | orR {A B : IntFormula P} {w : L} {R Γ Δ} :
      DraftLILDeriv ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩ → DraftLILDeriv ⟨R, Γ, Δ + {(w, A.or B)}⟩
  | andL {A B : IntFormula P} {w : L} {R Γ Δ} :
      DraftLILDeriv ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩ → DraftLILDeriv ⟨R, Γ + {(w, A.and B)}, Δ⟩
  | andR {A B : IntFormula P} {w : L} {R Γ Δ} : DraftLILDeriv ⟨R, Γ, Δ + {(w, A)}⟩ →
      DraftLILDeriv ⟨R, Γ, Δ + {(w, B)}⟩ → DraftLILDeriv ⟨R, Γ, Δ + {(w, A.and B)}⟩
  | impL {A B : IntFormula P} {w u : L} {R Γ Δ} :
      DraftLILDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩ →
      DraftLILDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩ →
      DraftLILDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ⟩
  | ref (w : L) {R Γ Δ} : DraftLILDeriv ⟨R + {(w, w)}, Γ, Δ⟩ → DraftLILDeriv ⟨R, Γ, Δ⟩
  | tra (w u v : L) {R Γ Δ} : DraftLILDeriv ⟨R + {(w, u)} + {(u, v)} + {(w, v)}, Γ, Δ⟩ →
      DraftLILDeriv ⟨R + {(w, u)} + {(u, v)}, Γ, Δ⟩
/-- Earlier-draft refined calculus $\mathsf{L'(IL)}$ using the earlier-draft $(\bot_l)$ rule
(requiring $w \leq u \in \mathcal{R}$), without $\mathsf{ref}$ or $\mathsf{tra}$. -/
inductive DraftLILPrimeDeriv {P : Type u} {L : Type v} : LILSeq P L → Type (max u v) where
  | id (p : P) (w u : L) (R Γ Δ) :
      DraftLILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩
  | rId (p : P) (w u : L) (R Γ Δ) :
      DirectedPath R w u → DraftLILPrimeDeriv ⟨R, Γ + {(w, .var p)}, Δ + {(u, .var p)}⟩
  | botL (w u : L) (R Γ Δ) : DraftLILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, .bot)}, Δ⟩
  | impR {A B : IntFormula P} {w u : L} {R Γ Δ} :
      ¬ (LILSeq.mk R Γ (Δ + {(w, A.imp B)})).occurs u →
      DraftLILPrimeDeriv ⟨R + {(w, u)}, Γ + {(u, A)}, Δ + {(u, B)}⟩ →
      DraftLILPrimeDeriv ⟨R, Γ, Δ + {(w, A.imp B)}⟩
  | orL {A B : IntFormula P} {w : L} {R Γ Δ} : DraftLILPrimeDeriv ⟨R, Γ + {(w, A)}, Δ⟩ →
      DraftLILPrimeDeriv ⟨R, Γ + {(w, B)}, Δ⟩ → DraftLILPrimeDeriv ⟨R, Γ + {(w, A.or B)}, Δ⟩
  | orR {A B : IntFormula P} {w : L} {R Γ Δ} :
      DraftLILPrimeDeriv ⟨R, Γ, Δ + {(w, A)} + {(w, B)}⟩ →
      DraftLILPrimeDeriv ⟨R, Γ, Δ + {(w, A.or B)}⟩
  | andL {A B : IntFormula P} {w : L} {R Γ Δ} :
      DraftLILPrimeDeriv ⟨R, Γ + {(w, A)} + {(w, B)}, Δ⟩ →
      DraftLILPrimeDeriv ⟨R, Γ + {(w, A.and B)}, Δ⟩
  | andR {A B : IntFormula P} {w : L} {R Γ Δ} : DraftLILPrimeDeriv ⟨R, Γ, Δ + {(w, A)}⟩ →
      DraftLILPrimeDeriv ⟨R, Γ, Δ + {(w, B)}⟩ → DraftLILPrimeDeriv ⟨R, Γ, Δ + {(w, A.and B)}⟩
  | impL {A B : IntFormula P} {w u : L} {R Γ Δ} :
      DraftLILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩ →
      DraftLILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩ →
      DraftLILPrimeDeriv ⟨R + {(w, u)}, Γ + {(w, A.imp B)}, Δ⟩
  | pImpL {A B : IntFormula P} {w u : L} {R Γ Δ} : DirectedPath R w u →
      DraftLILPrimeDeriv ⟨R, Γ + {(w, A.imp B)} + {(u, B)}, Δ⟩ →
      DraftLILPrimeDeriv ⟨R, Γ + {(w, A.imp B)}, Δ + {(u, A)}⟩ →
      DraftLILPrimeDeriv ⟨R, Γ + {(w, A.imp B)}, Δ⟩
private lemma not_occurs_bot_imp_singleton {w u : L} (hne : u ≠ w) (p : P) :
    ¬ (LILSeq.mk 0 0 (0 + {(w, IntFormula.bot.imp (.var p))})).occurs u := by
  simp [LILSeq.occurs, hne.symm]
/-- In the earlier-draft $\mathsf{L(IL)}$ variant (with $\mathsf{ref}$),
$\emptyset \Rightarrow w : \bot \supset p$ is derivable using any distinct label `u ≠ w`. -/
theorem draftLILDeriv_bot_imp_var (w u : L) (hne : u ≠ w) (p : P) :
    DraftLILDeriv ⟨0, 0, {(w, IntFormula.bot.imp (.var p))}⟩ := by
  simpa using DraftLILDeriv.impR (not_occurs_bot_imp_singleton hne p)
    (DraftLILDeriv.ref u (DraftLILDeriv.botL u u (0 + {(w, u)}) 0 (0 + {(u, .var p)})))
/-- In $\mathsf{L'(IL)}$ (`main_BSL.tex`, `fig:labeled-calculus-Int`),
$\emptyset \Rightarrow w : \bot \supset p$ is derivable. -/
theorem lilPrimeDeriv_bot_imp_var (w u : L) (hne : u ≠ w) (p : P) :
    Nonempty (LILPrimeDeriv ⟨0, 0, {(w, IntFormula.bot.imp (.var p))}⟩) := by
  refine ⟨?_⟩
  simpa using LILPrimeDeriv.impR (not_occurs_bot_imp_singleton hne p)
    (.botL u (0 + {(w, u)}) 0 (0 + {(u, .var p)}))
private def BotImpInv (p : P) (S : LILSeq P L) : Prop :=
  (∀ x A, (x, A) ∈ S.ant → A = .bot ∧ ∀ y, (x, y) ∉ S.rels) ∧
  (∀ x B, (x, B) ∈ S.suc → B = IntFormula.bot.imp (.var p) ∨ B = .var p) ∧
  (∀ x, (x, .bot) ∈ S.ant → (x, IntFormula.bot.imp (.var p)) ∉ S.suc)
private lemma not_draftLILPrimeDeriv_of_inv {p : P} {S : LILSeq P L}
    (d : DraftLILPrimeDeriv S) (hinv : BotImpInv p S) : False := by
  induction d with
  | id q w _ _ _ _ | rId q w _ _ _ _ _ => cases (hinv.1 w (.var q) (by simp)).1
  | botL w u _ _ _ => exact (hinv.1 w .bot (by simp)).2 u (by simp)
  | @impR A B w u R Γ Δ hf _ ih =>
    rcases hinv.2.1 w (A.imp B) (by simp) with hEq | hEq
    · cases hEq; rw [LILSeq.not_occurs_iff] at hf
      refine ih ⟨fun x C hxC ↦ ?_, fun x C hxC ↦ ?_, fun x hxB hxI ↦ ?_⟩
      · rcases Multiset.mem_add.mp hxC with hxC' | hxC'
        · obtain ⟨rfl, hno⟩ := hinv.1 x C hxC'
          refine ⟨rfl, fun y hy ↦ (Multiset.mem_add.mp hy).elim (hno y) fun hy' ↦ ?_⟩
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Multiset.mem_singleton.mp hy')
          exact hinv.2.2 x hxC' (by simp)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp hxC')
          refine ⟨rfl, fun y hy ↦ (Multiset.mem_add.mp hy).elim
            (fun hy' ↦ (hf.1 (x, y) hy').1 rfl) fun hy' ↦ hf.2.2 (w, IntFormula.bot.imp (.var p))
              (by simp) (Prod.mk.inj (Multiset.mem_singleton.mp hy')).1.symm⟩
      · exact (Multiset.mem_add.mp hxC).elim (fun h ↦ hinv.2.1 x C (by simp [h]))
          (fun h ↦ Or.inr (Prod.mk.inj (Multiset.mem_singleton.mp h)).2)
      · rcases Multiset.mem_add.mp hxI with hxI' | hxI'
        · exact (Multiset.mem_add.mp hxB).elim (fun h ↦ hinv.2.2 x h (by simp [hxI'])) fun h ↦
            hf.2.2 (x, IntFormula.bot.imp (.var p)) (by simp [hxI'])
              (Prod.mk.inj (Multiset.mem_singleton.mp h)).1
        · cases (Prod.mk.inj (Multiset.mem_singleton.mp hxI')).2
    · cases hEq
  | @orL A B w _ _ _ _ _ _ _ => cases (hinv.1 w (A.or B) (by simp)).1
  | @andL A B w _ _ _ _ _ => cases (hinv.1 w (A.and B) (by simp)).1
  | @orR A B w _ _ _ _ _ => rcases hinv.2.1 w (A.or B) (by simp) with h | h <;> cases h
  | @andR A B w _ _ _ _ _ _ _ => rcases hinv.2.1 w (A.and B) (by simp) with h | h <;> cases h
  | @impL A B w _ _ _ _ _ _ _ _ | @pImpL A B w _ _ _ _ _ _ _ _ _ =>
    cases (hinv.1 w (A.imp B) (by simp)).1
/-- Counterexample for the earlier-draft $(\bot_l)$ variant requiring $w \leq u$ (already corrected
in `arXiv:2312.03426v2`): under that variant, $\emptyset \Rightarrow w : \bot \supset p$ has
NO derivation in $\mathsf{L'(IL)}$. -/
theorem not_draftLILPrimeDeriv_bot_imp_var (w : L) (p : P) :
    IsEmpty (DraftLILPrimeDeriv ⟨0, 0, {(w, IntFormula.bot.imp (.var p))}⟩) :=
  ⟨fun d ↦ not_draftLILPrimeDeriv_of_inv d ⟨fun _ _ h ↦ (Multiset.notMem_zero _ h).elim,
    fun _ _ h ↦ Or.inl (Prod.mk.inj (Multiset.mem_singleton.mp h)).2,
    fun _ h ↦ (Multiset.notMem_zero _ h).elim⟩⟩
/-- Compatibility alias for `DraftLILDeriv`. -/
abbrev PrintedLILDeriv {P : Type u} {L : Type v} : LILSeq P L → Prop := DraftLILDeriv
/-- Compatibility alias for `DraftLILPrimeDeriv`. -/
abbrev PrintedLILPrimeDeriv {P : Type u} {L : Type v} : LILSeq P L → Type (max u v) :=
  DraftLILPrimeDeriv
/-- Compatibility alias for `draftLILDeriv_bot_imp_var`. -/
theorem printedLILDeriv_bot_imp_var (w u : L) (hne : u ≠ w) (p : P) :
    PrintedLILDeriv ⟨0, 0, {(w, IntFormula.bot.imp (.var p))}⟩ :=
  draftLILDeriv_bot_imp_var w u hne p
/-- Compatibility alias for `not_draftLILPrimeDeriv_bot_imp_var`. -/
theorem not_printedLILPrimeDeriv_bot_imp_var (w : L) (p : P) :
    IsEmpty (PrintedLILPrimeDeriv ⟨0, 0, {(w, IntFormula.bot.imp (.var p))}⟩) :=
  not_draftLILPrimeDeriv_bot_imp_var w p
end DraftBotLVariant
end Papers.arxiv_2312_03426
