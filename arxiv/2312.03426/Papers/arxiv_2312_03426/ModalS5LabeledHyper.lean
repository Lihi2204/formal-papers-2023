module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tim S. Lyon, Agata Ciabattoni, Didier Galmiche, Marianna Girlando, Dominique Larchey-Wendling,
Daniel Méry, Nicola Olivetti, and Revantha Ramanayake, "Internal and External Calculi: Ordering
the Jungle without Being Lost in Translations", arXiv:2312.03426 (published DOI
10.18778/0138-0680.2025.02), https://arxiv.org/abs/2312.03426. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2312_03426.ModalS5Semantics

/-!
# Modal Logic S5: Labeled–Hypersequent Isomorphism and Formula Translation

This module formalizes Section 3.1 and the $\mathsf{S5}$
hypersequent formula translation from Section 4.1 of Lyon et al.
(`arXiv:2312.03426`):

- Gentzen sequents (`S5Seq`), hypersequents (`S5HyperSeq`), and labeled sequents (`S5LabeledSeq`)
  with their hypersequent projection `S5LabeledSeq.toHyperSeq`.
- The labeled calculus $\mathsf{L(S5)}$ (`L5Deriv`) and corresponding hypersequent calculus
  $\mathsf{H(S5)}$ (`H5Deriv`), together with the shared rule-tree skeleton `S5RuleSkeleton`.
- Mutual rule-for-rule translations `L5Deriv.toH5Deriv` and `H5Deriv.toL5Deriv`, proving exact
  height preservation (`H5Deriv.height_toH5Deriv`, `H5Deriv.height_toL5Deriv`), exact rule-tree
  skeleton preservation (`H5Deriv.skeleton_toH5Deriv`, `H5Deriv.skeleton_toL5Deriv`), the
  round-trip derivation isomorphism (`H5Deriv.toH5Deriv_toL5Deriv`), soundness with respect to
  simplified $\mathsf{S5}$ semantics, and a worked derivation for axiom $5$.
- The Section 4.1 formula translation `hyperSeqFormula`
  ($\tau(\Gamma_1 \Rightarrow \Delta_1 \mid \cdots \mid \Gamma_n \Rightarrow \Delta_n) =
  \Box(\bigwedge \Gamma_1 \to \bigvee \Delta_1) \lor \cdots \lor
  \Box(\bigwedge \Gamma_n \to \bigvee \Delta_n)$) and its semantic equivalence with simplified
  $\mathsf{S5}$ hypersequent validity (`simplifiedSatisfies_hyperSeqFormula_iff`).

## Main declarations

- `Papers.arxiv_2312_03426.S5Seq`, `Papers.arxiv_2312_03426.S5HyperSeq`,
  `Papers.arxiv_2312_03426.S5LabeledSeq`, `Papers.arxiv_2312_03426.S5RuleSkeleton`.
- `Papers.arxiv_2312_03426.L5Deriv`, `Papers.arxiv_2312_03426.H5Deriv`,
  `Papers.arxiv_2312_03426.L5Deriv.toH5Deriv`, `Papers.arxiv_2312_03426.H5Deriv.toL5Deriv`,
  `Papers.arxiv_2312_03426.H5Deriv.height_toH5Deriv`,
  `Papers.arxiv_2312_03426.H5Deriv.height_toL5Deriv`,
  `Papers.arxiv_2312_03426.H5Deriv.skeleton_toH5Deriv`,
  `Papers.arxiv_2312_03426.H5Deriv.skeleton_toL5Deriv`,
  `Papers.arxiv_2312_03426.H5Deriv.toH5Deriv_toL5Deriv`.
- `Papers.arxiv_2312_03426.H5Deriv.seqHoldsAt`, `Papers.arxiv_2312_03426.H5Deriv.sound`,
  `Papers.arxiv_2312_03426.L5Deriv.sound`, `Papers.arxiv_2312_03426.H5Deriv.axiomFiveExample`,
  `Papers.arxiv_2312_03426.L5Deriv.axiomFiveExample`.
- `Papers.arxiv_2312_03426.s5SeqFormula`, `Papers.arxiv_2312_03426.hyperSeqFormula`,
  `Papers.arxiv_2312_03426.simplifiedSatisfies_hyperSeqFormula_iff`,
  `Papers.arxiv_2312_03426.isS5Valid_hyperSeqFormula_iff`.

## Source correspondence

- `main_BSL.tex` (§2.2, lines 982–1095; §3.1, lines 2074–2231):
  `S5LabeledSeq`, `L5Deriv`, `H5Deriv`, `L5Deriv.toH5Deriv`, `H5Deriv.toL5Deriv`,
  `H5Deriv.toH5Deriv_toL5Deriv`.
- `main_BSL.tex` (§4.1, line 4353, hypersequent translation $\tau$):
  `s5SeqFormula`, `hyperSeqFormula`, `simplifiedSatisfies_hyperSeqFormula_iff`.

## Formalization Notes

- `SimplifiedSatisfies` / `SimplifiedValid` (`main_BSL.tex:296-312`) and the worked axiom $5$
  derivation (`main_BSL.tex:2233-2271`, `H5Deriv.axiomFiveExample`, `L5Deriv.axiomFiveExample`)
  are inside `\begin{comment}...\end{comment}` blocks in the compiled `arXiv:2312.03426v2` TeX
  source, and are formalized here in full alongside the active §3.1 and §4.1 results.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v w

/-- A classical Gentzen sequent $\Gamma \Rightarrow \Delta$ over `S5Formula P`. -/
abbrev S5Seq (P : Type u) : Type u := Multiset (S5Formula P) × Multiset (S5Formula P)

/-- A hypersequent over `S5Formula P`, represented as a multiset of Gentzen sequents. -/
abbrev S5HyperSeq (P : Type u) : Type u := Multiset (S5Seq P)

/-- A labeled sequent in $\mathsf{L(S5)}$ with active labels `labels : Finset L` and component map
`comp : L → S5Seq P`. -/
@[ext]
structure S5LabeledSeq (P : Type u) (L : Type v) : Type (max u v) where
  /-- Active label set occurring in the labeled sequent. -/
  labels : Finset L
  /-- Gentzen sequent component at each label. -/
  comp : L → S5Seq P

namespace S5LabeledSeq

variable {P : Type u} {L : Type v}

/-- Update the sequent component at label `w` to `s`. -/
def update [DecidableEq L] (S : S5LabeledSeq P L) (w : L) (s : S5Seq P) : S5LabeledSeq P L :=
  ⟨S.labels, Function.update S.comp w s⟩

/-- Definitional expansion of `S5LabeledSeq.update`. -/
lemma update_def [DecidableEq L] (S : S5LabeledSeq P L) (w : L) (s : S5Seq P) :
    S.update w s = ⟨S.labels, Function.update S.comp w s⟩ := by rfl

/-- Updating a label component preserves the active label set. -/
@[simp, grind =]
theorem labels_update [DecidableEq L] (S : S5LabeledSeq P L) (w : L) (s : S5Seq P) :
    (S.update w s).labels = S.labels := by rfl

/-- Reading the updated label yields the new sequent component. -/
@[simp, grind =]
theorem comp_update_self [DecidableEq L] (S : S5LabeledSeq P L) (w : L) (s : S5Seq P) :
    (S.update w s).comp w = s := by
  cases S; simp [update]

/-- Reading any distinct label after an update yields the unchanged component. -/
theorem comp_update_of_ne [DecidableEq L] (S : S5LabeledSeq P L) {w u : L} (h : u ≠ w)
    (s : S5Seq P) : (S.update w s).comp u = S.comp u := by
  cases S; simp [update, h]

/-- Add a fresh label `y` with component `s` to `S`. -/
def insertLabel [DecidableEq L] (S : S5LabeledSeq P L) (y : L) (s : S5Seq P) : S5LabeledSeq P L :=
  ⟨insert y S.labels, Function.update S.comp y s⟩

/-- Definitional expansion of `S5LabeledSeq.insertLabel`. -/
lemma insertLabel_def [DecidableEq L] (S : S5LabeledSeq P L) (y : L) (s : S5Seq P) :
    S.insertLabel y s = ⟨insert y S.labels, Function.update S.comp y s⟩ := by rfl

/-- Inserting a label adds it to the active label set. -/
@[simp, grind =]
theorem labels_insertLabel [DecidableEq L] (S : S5LabeledSeq P L) (y : L) (s : S5Seq P) :
    (S.insertLabel y s).labels = insert y S.labels := by rfl

/-- Reading the inserted label yields its assigned component. -/
@[simp, grind =]
theorem comp_insertLabel_self [DecidableEq L] (S : S5LabeledSeq P L) (y : L) (s : S5Seq P) :
    (S.insertLabel y s).comp y = s := by
  cases S; simp [insertLabel]

/-- Reading any distinct label after insertion yields its previous component. -/
theorem comp_insertLabel_of_ne [DecidableEq L] (S : S5LabeledSeq P L) {y u : L} (h : u ≠ y)
    (s : S5Seq P) : (S.insertLabel y s).comp u = S.comp u := by
  cases S; simp [insertLabel, h]

/-- Translation $\mathcal{H}(\Gamma \Rightarrow \Delta)$ sending a labeled sequent to its
hypersequent. -/
def toHyperSeq (S : S5LabeledSeq P L) : S5HyperSeq P := S.labels.val.map S.comp

/-- Definitional expansion of `S5LabeledSeq.toHyperSeq`. -/
lemma toHyperSeq_def (S : S5LabeledSeq P L) : S.toHyperSeq = S.labels.val.map S.comp := by rfl

private theorem finset_val_eq_cons_erase {α : Type*} [DecidableEq α] (s : Finset α) {a : α}
    (ha : a ∈ s) : s.val = a ::ₘ (s.erase a).val := by
  rw [← congrArg Finset.val (Finset.insert_erase ha),
    Finset.insert_val_of_notMem (Finset.notMem_erase a s)]

/-- Updating label `w ∈ S.labels` replaces `S.comp w` with `s` in `S.toHyperSeq`. -/
theorem toHyperSeq_update [DecidableEq L] (S : S5LabeledSeq P L) {w : L} (hw : w ∈ S.labels)
    (s : S5Seq P) : (S.update w s).toHyperSeq = s ::ₘ (S.labels.erase w).val.map S.comp := by
  have hmap : (S.labels.erase w).val.map (Function.update S.comp w s) =
      (S.labels.erase w).val.map S.comp :=
    Multiset.map_congr rfl fun u hu ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  simp only [toHyperSeq, update, finset_val_eq_cons_erase S.labels hw, Multiset.map_cons,
    Function.update_self, hmap]

/-- Splitting `S.toHyperSeq` at a label `w ∈ S.labels`. -/
theorem toHyperSeq_eq_cons [DecidableEq L] (S : S5LabeledSeq P L) {w : L} (hw : w ∈ S.labels) :
    S.toHyperSeq = S.comp w ::ₘ (S.labels.erase w).val.map S.comp := by
  simp only [toHyperSeq, finset_val_eq_cons_erase S.labels hw, Multiset.map_cons]

/-- Splitting `S.toHyperSeq` at two distinct labels `x, y ∈ S.labels`. -/
theorem toHyperSeq_eq_cons_two [DecidableEq L] (S : S5LabeledSeq P L) {x y : L}
    (hx : x ∈ S.labels) (hy : y ∈ S.labels) (hxy : x ≠ y) :
    S.toHyperSeq = S.comp x ::ₘ S.comp y ::ₘ ((S.labels.erase x).erase y).val.map S.comp := by
  rw [toHyperSeq, finset_val_eq_cons_erase S.labels hx,
    finset_val_eq_cons_erase (S.labels.erase x) (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)]
  simp only [Multiset.map_cons]

/-- Updating the second of two distinct labels `x, y ∈ S.labels` replaces `y` in `S.toHyperSeq`. -/
theorem toHyperSeq_update_two [DecidableEq L] (S : S5LabeledSeq P L) {x y : L}
    (hx : x ∈ S.labels) (hy : y ∈ S.labels) (hxy : x ≠ y) (s : S5Seq P) :
    (S.update y s).toHyperSeq =
      S.comp x ::ₘ s ::ₘ ((S.labels.erase x).erase y).val.map S.comp := by
  have hx' : x ∈ (S.update y s).labels := hx
  have hy' : y ∈ (S.update y s).labels := hy
  rw [(S.update y s).toHyperSeq_eq_cons_two hx' hy' hxy]
  have hmap : ((S.labels.erase x).erase y).val.map (Function.update S.comp y s) =
      ((S.labels.erase x).erase y).val.map S.comp :=
    Multiset.map_congr rfl fun u hu ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  simp only [update, Function.update_of_ne hxy, Function.update_self, hmap]

/-- Inserting a fresh label `y ∉ S.labels` adds its component to `S.toHyperSeq`. -/
theorem toHyperSeq_insertLabel [DecidableEq L] (S : S5LabeledSeq P L) {y : L}
    (hy : y ∉ S.labels) (s : S5Seq P) :
    (S.insertLabel y s).toHyperSeq = s ::ₘ S.toHyperSeq := by
  have hmap : S.labels.val.map (Function.update S.comp y s) = S.labels.val.map S.comp := by
    refine Multiset.map_congr rfl fun u hu ↦ ?_
    have hne : u ≠ y := fun h ↦ hy (h ▸ hu)
    simp [Function.update_of_ne hne]
  simp only [toHyperSeq, insertLabel, Finset.insert_val_of_notMem hy, Multiset.map_cons,
    Function.update_self, hmap]

end S5LabeledSeq

/-- Rule-tree skeleton shared 1-to-1 by $\mathsf{L(S5)}$ and $\mathsf{H(S5)}$ derivations,
recording the exact rule constructor and active formula(s) at every node. -/
inductive S5RuleSkeleton (P : Type u) : Type u where
  /-- Identity axiom `(id)` on propositional atom `p`. -/
  | id (p : P)
  /-- Falsum left axiom `(\bot_l)`. -/
  | botL
  /-- Left disjunction rule `(\lor_l)` on `A \lor B`. -/
  | orL (A B : S5Formula P) (d₁ d₂ : S5RuleSkeleton P)
  /-- Right disjunction rule `(\lor_r)` on `A \lor B`. -/
  | orR (A B : S5Formula P) (d : S5RuleSkeleton P)
  /-- Left conjunction rule `(\land_l)` on `A \land B`. -/
  | andL (A B : S5Formula P) (d : S5RuleSkeleton P)
  /-- Right conjunction rule `(\land_r)` on `A \land B`. -/
  | andR (A B : S5Formula P) (d₁ d₂ : S5RuleSkeleton P)
  /-- Left implication rule `(→L)` on `A → B`. -/
  | impL (A B : S5Formula P) (d₁ d₂ : S5RuleSkeleton P)
  /-- Right implication rule `(→R)` on `A → B`. -/
  | impR (A B : S5Formula P) (d : S5RuleSkeleton P)
  /-- Right necessity rule `(□R)` on `□A`. -/
  | boxR (A : S5Formula P) (d : S5RuleSkeleton P)
  /-- Same-component left necessity rule `(□L₁)` on `□A`. -/
  | boxL₁ (A : S5Formula P) (d : S5RuleSkeleton P)
  /-- Cross-component left necessity rule `(□L₂)` on `□A`. -/
  | boxL₂ (A : S5Formula P) (d : S5RuleSkeleton P)
  deriving DecidableEq

namespace S5RuleSkeleton

variable {P : Type u}

/-- Height of a rule-tree skeleton. -/
@[simp, grind =]
def height : S5RuleSkeleton P → ℕ
  | .id _ | .botL => 1
  | .orR _ _ d | .andL _ _ d | .impR _ _ d | .boxR _ d | .boxL₁ _ d | .boxL₂ _ d => d.height + 1
  | .orL _ _ d₁ d₂ | .andR _ _ d₁ d₂ | .impL _ _ d₁ d₂ => max d₁.height d₂.height + 1

end S5RuleSkeleton

/-- Derivations in the labeled calculus $\mathsf{L(S5)}$ (`main_BSL.tex`,
`fig:s5-hpyersequent-rules`, lines 2079–2168). -/
inductive L5Deriv {P : Type u} {L : Type v} [DecidableEq L] : S5LabeledSeq P L → Type (max u v)
  where
  /-- Identity leaf `(id)` at label `w` for atom `p`. -/
  | id (S : S5LabeledSeq P L) (w : L) (hw : w ∈ S.labels) (p : P) (Γ Δ : Multiset (S5Formula P))
      (hc : S.comp w = (.atom p ::ₘ Γ, .atom p ::ₘ Δ)) : L5Deriv S
  /-- Falsum left leaf `(\bot_l)` at label `w`. -/
  | botL (S : S5LabeledSeq P L) (w : L) (hw : w ∈ S.labels) (Γ Δ : Multiset (S5Formula P))
      (hc : S.comp w = (.bot ::ₘ Γ, Δ)) : L5Deriv S
  /-- Left disjunction rule `(\lor_l)` at label `w`. -/
  | orL (S : S5LabeledSeq P L) (w : L) (hw : w ∈ S.labels) (A B : S5Formula P)
      (Γ Δ : Multiset (S5Formula P)) (hc : S.comp w = (A.or B ::ₘ Γ, Δ)) :
      L5Deriv (S.update w (A ::ₘ Γ, Δ)) → L5Deriv (S.update w (B ::ₘ Γ, Δ)) → L5Deriv S
  /-- Right disjunction rule `(\lor_r)` at label `w`. -/
  | orR (S : S5LabeledSeq P L) (w : L) (hw : w ∈ S.labels) (A B : S5Formula P)
      (Γ Δ : Multiset (S5Formula P)) (hc : S.comp w = (Γ, A.or B ::ₘ Δ)) :
      L5Deriv (S.update w (Γ, A ::ₘ B ::ₘ Δ)) → L5Deriv S
  /-- Left conjunction rule `(\land_l)` at label `w`. -/
  | andL (S : S5LabeledSeq P L) (w : L) (hw : w ∈ S.labels) (A B : S5Formula P)
      (Γ Δ : Multiset (S5Formula P)) (hc : S.comp w = (A.and B ::ₘ Γ, Δ)) :
      L5Deriv (S.update w (A ::ₘ B ::ₘ Γ, Δ)) → L5Deriv S
  /-- Right conjunction rule `(\land_r)` at label `w`. -/
  | andR (S : S5LabeledSeq P L) (w : L) (hw : w ∈ S.labels) (A B : S5Formula P)
      (Γ Δ : Multiset (S5Formula P)) (hc : S.comp w = (Γ, A.and B ::ₘ Δ)) :
      L5Deriv (S.update w (Γ, A ::ₘ Δ)) → L5Deriv (S.update w (Γ, B ::ₘ Δ)) → L5Deriv S
  /-- Left implication rule `(→L)` at label `w`. -/
  | impL (S : S5LabeledSeq P L) (w : L) (hw : w ∈ S.labels) (A B : S5Formula P)
      (Γ Δ : Multiset (S5Formula P)) (hc : S.comp w = (A.imp B ::ₘ Γ, Δ)) :
      L5Deriv (S.update w (Γ, A ::ₘ Δ)) → L5Deriv (S.update w (B ::ₘ Γ, Δ)) → L5Deriv S
  /-- Right implication rule `(→R)` at label `w`. -/
  | impR (S : S5LabeledSeq P L) (w : L) (hw : w ∈ S.labels) (A B : S5Formula P)
      (Γ Δ : Multiset (S5Formula P)) (hc : S.comp w = (Γ, A.imp B ::ₘ Δ)) :
      L5Deriv (S.update w (A ::ₘ Γ, B ::ₘ Δ)) → L5Deriv S
  /-- Right necessity rule `(□R)` creating fresh label `y ∉ S.labels`. -/
  | boxR (S : S5LabeledSeq P L) (x y : L) (hx : x ∈ S.labels) (hy : y ∉ S.labels) (A : S5Formula P)
      (Γ Δ : Multiset (S5Formula P)) (hc : S.comp x = (Γ, A.box ::ₘ Δ)) :
      L5Deriv ((S.update x (Γ, Δ)).insertLabel y (0, {A})) → L5Deriv S
  /-- Same-label left necessity rule `(□L₁)` at label `x`. -/
  | boxL₁ (S : S5LabeledSeq P L) (x : L) (hx : x ∈ S.labels) (A : S5Formula P)
      (Γ Δ : Multiset (S5Formula P)) (hc : S.comp x = (A.box ::ₘ Γ, Δ)) :
      L5Deriv (S.update x (A ::ₘ A.box ::ₘ Γ, Δ)) → L5Deriv S
  /-- Cross-label left necessity rule `(□L₂)` from `x` to distinct label `y`. -/
  | boxL₂ (S : S5LabeledSeq P L) (x y : L) (hx : x ∈ S.labels) (hy : y ∈ S.labels) (hxy : x ≠ y)
      (A : S5Formula P) (Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (S5Formula P))
      (hc₁ : S.comp x = (A.box ::ₘ Γ₁, Δ₁)) (hc₂ : S.comp y = (Γ₂, Δ₂)) :
      L5Deriv (S.update y (A ::ₘ Γ₂, Δ₂)) → L5Deriv S

/-- Derivations in the hypersequent calculus $\mathsf{H(S5)}$ (`main_BSL.tex`,
`fig:hyperseq-sfive`, lines 982–1095). -/
inductive H5Deriv {P : Type u} : S5HyperSeq P → Type u where
  /-- Identity leaf `(id)` on atom `p`. -/
  | id (p : P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((.atom p ::ₘ Γ, .atom p ::ₘ Δ) ::ₘ H)
  /-- Falsum left leaf `(\bot_l)`. -/
  | botL (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((.bot ::ₘ Γ, Δ) ::ₘ H)
  /-- Left disjunction rule `(\lor_l)`. -/
  | orL (A B : S5Formula P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((A ::ₘ Γ, Δ) ::ₘ H) → H5Deriv ((B ::ₘ Γ, Δ) ::ₘ H) →
        H5Deriv ((A.or B ::ₘ Γ, Δ) ::ₘ H)
  /-- Right disjunction rule `(\lor_r)`. -/
  | orR (A B : S5Formula P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((Γ, A ::ₘ B ::ₘ Δ) ::ₘ H) → H5Deriv ((Γ, A.or B ::ₘ Δ) ::ₘ H)
  /-- Left conjunction rule `(\land_l)`. -/
  | andL (A B : S5Formula P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((A ::ₘ B ::ₘ Γ, Δ) ::ₘ H) → H5Deriv ((A.and B ::ₘ Γ, Δ) ::ₘ H)
  /-- Right conjunction rule `(\land_r)`. -/
  | andR (A B : S5Formula P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((Γ, A ::ₘ Δ) ::ₘ H) → H5Deriv ((Γ, B ::ₘ Δ) ::ₘ H) →
        H5Deriv ((Γ, A.and B ::ₘ Δ) ::ₘ H)
  /-- Left implication rule `(→L)`. -/
  | impL (A B : S5Formula P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((Γ, A ::ₘ Δ) ::ₘ H) → H5Deriv ((B ::ₘ Γ, Δ) ::ₘ H) →
        H5Deriv ((A.imp B ::ₘ Γ, Δ) ::ₘ H)
  /-- Right implication rule `(→R)`. -/
  | impR (A B : S5Formula P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((A ::ₘ Γ, B ::ₘ Δ) ::ₘ H) → H5Deriv ((Γ, A.imp B ::ₘ Δ) ::ₘ H)
  /-- Right necessity rule `(□R)`. -/
  | boxR (A : S5Formula P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((0, {A}) ::ₘ (Γ, Δ) ::ₘ H) → H5Deriv ((Γ, A.box ::ₘ Δ) ::ₘ H)
  /-- Same-component left necessity rule `(□L₁)`. -/
  | boxL₁ (A : S5Formula P) (Γ Δ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((A ::ₘ A.box ::ₘ Γ, Δ) ::ₘ H) → H5Deriv ((A.box ::ₘ Γ, Δ) ::ₘ H)
  /-- Cross-component left necessity rule `(□L₂)`. -/
  | boxL₂ (A : S5Formula P) (Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (S5Formula P)) (H : S5HyperSeq P) :
      H5Deriv ((A.box ::ₘ Γ₁, Δ₁) ::ₘ (A ::ₘ Γ₂, Δ₂) ::ₘ H) →
        H5Deriv ((A.box ::ₘ Γ₁, Δ₁) ::ₘ (Γ₂, Δ₂) ::ₘ H)

namespace H5Deriv

variable {P : Type u}

/-- Transport an `H5Deriv` across an equality of hypersequents. -/
def cast {H₁ H₂ : S5HyperSeq P} (h : H₁ = H₂) (d : H5Deriv H₁) : H5Deriv H₂ := h ▸ d

/-- Height of an $\mathsf{H(S5)}$ derivation. -/
@[simp, grind =]
def height : ∀ {H : S5HyperSeq P}, H5Deriv H → ℕ
  | _, .id _ _ _ _ | _, .botL _ _ _ => 1
  | _, .orR _ _ _ _ _ d | _, .andL _ _ _ _ _ d | _, .impR _ _ _ _ _ d
  | _, .boxR _ _ _ _ d | _, .boxL₁ _ _ _ _ d | _, .boxL₂ _ _ _ _ _ _ d => d.height + 1
  | _, .orL _ _ _ _ _ d₁ d₂ | _, .andR _ _ _ _ _ d₁ d₂
  | _, .impL _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1

/-- Rule-tree skeleton of an $\mathsf{H(S5)}$ derivation. -/
@[simp, grind =]
def skeleton : ∀ {H : S5HyperSeq P}, H5Deriv H → S5RuleSkeleton P
  | _, .id p _ _ _ => .id p
  | _, .botL _ _ _ => .botL
  | _, .orL A B _ _ _ d₁ d₂ => .orL A B d₁.skeleton d₂.skeleton
  | _, .orR A B _ _ _ d => .orR A B d.skeleton
  | _, .andL A B _ _ _ d => .andL A B d.skeleton
  | _, .andR A B _ _ _ d₁ d₂ => .andR A B d₁.skeleton d₂.skeleton
  | _, .impL A B _ _ _ d₁ d₂ => .impL A B d₁.skeleton d₂.skeleton
  | _, .impR A B _ _ _ d => .impR A B d.skeleton
  | _, .boxR A _ _ _ d => .boxR A d.skeleton
  | _, .boxL₁ A _ _ _ d => .boxL₁ A d.skeleton
  | _, .boxL₂ A _ _ _ _ _ d => .boxL₂ A d.skeleton

/-- Transporting an `H5Deriv` preserves its height. -/
@[simp]
theorem height_cast {H₁ H₂ : S5HyperSeq P} (h : H₁ = H₂) (d : H5Deriv H₁) :
    (d.cast h).height = d.height := by subst h; rfl

/-- Transporting an `H5Deriv` preserves its rule-tree skeleton. -/
@[simp]
theorem skeleton_cast {H₁ H₂ : S5HyperSeq P} (h : H₁ = H₂) (d : H5Deriv H₁) :
    (d.cast h).skeleton = d.skeleton := by subst h; rfl

/-- The height of an `H5Deriv` equals the height of its rule-tree skeleton. -/
theorem height_skeleton {H : S5HyperSeq P} (d : H5Deriv H) : d.skeleton.height = d.height := by
  induction d <;> simp [*]

/-- Transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl {H : S5HyperSeq P} (d : H5Deriv H) : d.cast rfl = d := by rfl

/-- Consecutive transports compose along equality transitivity. -/
@[simp]
theorem cast_cast {H₁ H₂ H₃ : S5HyperSeq P} (h₁ : H₁ = H₂) (h₂ : H₂ = H₃) (d : H5Deriv H₁) :
    (d.cast h₁).cast h₂ = d.cast (h₁.trans h₂) := by subst h₁; subst h₂; rfl

end H5Deriv

namespace L5Deriv

variable {P : Type u} {L : Type v} [DecidableEq L]

/-- Height of an $\mathsf{L(S5)}$ derivation. -/
@[simp, grind =]
def height : ∀ {S : S5LabeledSeq P L}, L5Deriv S → ℕ
  | _, .id _ _ _ _ _ _ _ | _, .botL _ _ _ _ _ _ => 1
  | _, .orR _ _ _ _ _ _ _ _ d | _, .andL _ _ _ _ _ _ _ _ d | _, .impR _ _ _ _ _ _ _ _ d
  | _, .boxR _ _ _ _ _ _ _ _ _ d | _, .boxL₁ _ _ _ _ _ _ _ d
  | _, .boxL₂ _ _ _ _ _ _ _ _ _ _ _ _ _ d => d.height + 1
  | _, .orL _ _ _ _ _ _ _ _ d₁ d₂ | _, .andR _ _ _ _ _ _ _ _ d₁ d₂
  | _, .impL _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1

/-- Rule-tree skeleton of an $\mathsf{L(S5)}$ derivation. -/
@[simp, grind =]
def skeleton : ∀ {S : S5LabeledSeq P L}, L5Deriv S → S5RuleSkeleton P
  | _, .id _ _ _ p _ _ _ => .id p
  | _, .botL _ _ _ _ _ _ => .botL
  | _, .orL _ _ _ A B _ _ _ d₁ d₂ => .orL A B d₁.skeleton d₂.skeleton
  | _, .orR _ _ _ A B _ _ _ d => .orR A B d.skeleton
  | _, .andL _ _ _ A B _ _ _ d => .andL A B d.skeleton
  | _, .andR _ _ _ A B _ _ _ d₁ d₂ => .andR A B d₁.skeleton d₂.skeleton
  | _, .impL _ _ _ A B _ _ _ d₁ d₂ => .impL A B d₁.skeleton d₂.skeleton
  | _, .impR _ _ _ A B _ _ _ d => .impR A B d.skeleton
  | _, .boxR _ _ _ _ _ A _ _ _ d => .boxR A d.skeleton
  | _, .boxL₁ _ _ _ A _ _ _ d => .boxL₁ A d.skeleton
  | _, .boxL₂ _ _ _ _ _ _ A _ _ _ _ _ _ d => .boxL₂ A d.skeleton

/-- The height of an `L5Deriv` equals the height of its rule-tree skeleton. -/
theorem height_skeleton {S : S5LabeledSeq P L} (d : L5Deriv S) : d.skeleton.height = d.height := by
  induction d <;> simp [*]

/-- Forward rule-for-rule translation from $\mathsf{L(S5)}$ derivations to $\mathsf{H(S5)}$. -/
def toH5Deriv : ∀ {S : S5LabeledSeq P L}, L5Deriv S → H5Deriv S.toHyperSeq
  | S, .id _ w hw p Γ Δ hc =>
    (H5Deriv.id p Γ Δ ((S.labels.erase w).val.map S.comp)).cast
      (by rw [S.toHyperSeq_eq_cons hw, hc])
  | S, .botL _ w hw Γ Δ hc =>
    (H5Deriv.botL Γ Δ ((S.labels.erase w).val.map S.comp)).cast
      (by rw [S.toHyperSeq_eq_cons hw, hc])
  | S, .orL _ w hw A B Γ Δ hc d₁ d₂ =>
    (H5Deriv.orL A B Γ Δ ((S.labels.erase w).val.map S.comp)
      (d₁.toH5Deriv.cast (S.toHyperSeq_update hw _))
      (d₂.toH5Deriv.cast (S.toHyperSeq_update hw _))).cast (by rw [S.toHyperSeq_eq_cons hw, hc])
  | S, .orR _ w hw A B Γ Δ hc d =>
    (H5Deriv.orR A B Γ Δ ((S.labels.erase w).val.map S.comp)
      (d.toH5Deriv.cast (S.toHyperSeq_update hw _))).cast (by rw [S.toHyperSeq_eq_cons hw, hc])
  | S, .andL _ w hw A B Γ Δ hc d =>
    (H5Deriv.andL A B Γ Δ ((S.labels.erase w).val.map S.comp)
      (d.toH5Deriv.cast (S.toHyperSeq_update hw _))).cast (by rw [S.toHyperSeq_eq_cons hw, hc])
  | S, .andR _ w hw A B Γ Δ hc d₁ d₂ =>
    (H5Deriv.andR A B Γ Δ ((S.labels.erase w).val.map S.comp)
      (d₁.toH5Deriv.cast (S.toHyperSeq_update hw _))
      (d₂.toH5Deriv.cast (S.toHyperSeq_update hw _))).cast (by rw [S.toHyperSeq_eq_cons hw, hc])
  | S, .impL _ w hw A B Γ Δ hc d₁ d₂ =>
    (H5Deriv.impL A B Γ Δ ((S.labels.erase w).val.map S.comp)
      (d₁.toH5Deriv.cast (S.toHyperSeq_update hw _))
      (d₂.toH5Deriv.cast (S.toHyperSeq_update hw _))).cast (by rw [S.toHyperSeq_eq_cons hw, hc])
  | S, .impR _ w hw A B Γ Δ hc d =>
    (H5Deriv.impR A B Γ Δ ((S.labels.erase w).val.map S.comp)
      (d.toH5Deriv.cast (S.toHyperSeq_update hw _))).cast (by rw [S.toHyperSeq_eq_cons hw, hc])
  | S, .boxR _ x y hx hy A Γ Δ hc d =>
    (H5Deriv.boxR A Γ Δ ((S.labels.erase x).val.map S.comp) (d.toH5Deriv.cast (by
      have hy' : y ∉ (S.update x (Γ, Δ)).labels := hy
      rw [(S.update x (Γ, Δ)).toHyperSeq_insertLabel hy', S.toHyperSeq_update hx]))).cast
      (by rw [S.toHyperSeq_eq_cons hx, hc])
  | S, .boxL₁ _ x hx A Γ Δ hc d =>
    (H5Deriv.boxL₁ A Γ Δ ((S.labels.erase x).val.map S.comp)
      (d.toH5Deriv.cast (S.toHyperSeq_update hx _))).cast (by rw [S.toHyperSeq_eq_cons hx, hc])
  | S, .boxL₂ _ x y hx hy hxy A Γ₁ Δ₁ Γ₂ Δ₂ hc₁ hc₂ d =>
    (H5Deriv.boxL₂ A Γ₁ Δ₁ Γ₂ Δ₂ (((S.labels.erase x).erase y).val.map S.comp) (d.toH5Deriv.cast
      (by rw [S.toHyperSeq_update_two hx hy hxy, hc₁]))).cast
      (by rw [S.toHyperSeq_eq_cons_two hx hy hxy, hc₁, hc₂])

end L5Deriv

namespace H5Deriv

variable {P : Type u}

/-- The forward translation `L5Deriv.toH5Deriv` strictly preserves derivation height. -/
theorem height_toH5Deriv {L : Type v} [DecidableEq L] {S : S5LabeledSeq P L} (d : L5Deriv S) :
    d.toH5Deriv.height = d.height := by
  induction d <;> simp only [L5Deriv.toH5Deriv, height_cast, height, L5Deriv.height, *]

/-- The forward translation `L5Deriv.toH5Deriv` strictly preserves the rule-tree skeleton. -/
theorem skeleton_toH5Deriv {L : Type v} [DecidableEq L] {S : S5LabeledSeq P L} (d : L5Deriv S) :
    d.toH5Deriv.skeleton = d.skeleton := by
  induction d <;> simp only [L5Deriv.toH5Deriv, skeleton_cast, skeleton, L5Deriv.skeleton, *]

/-- Splitting witness for lifting a single-component hypersequent match back to a label in `S`. -/
theorem exists_label_of_toHyperSeq_eq_cons {L : Type v} [DecidableEq L]
    {S : S5LabeledSeq P L} {s : S5Seq P} {H : S5HyperSeq P} (h : S.toHyperSeq = s ::ₘ H) :
    ∃ w ∈ S.labels, S.comp w = s ∧ (S.labels.erase w).val.map S.comp = H := by
  have hmem : s ∈ S.labels.val.map S.comp := by
    rw [← S.toHyperSeq_def, h]; exact Multiset.mem_cons_self s H
  obtain ⟨w, hw, hcomp⟩ := Multiset.mem_map.mp hmem
  refine ⟨w, hw, hcomp, ?_⟩
  have heq := S.toHyperSeq_eq_cons hw
  rw [h, hcomp] at heq
  exact (Multiset.cons_inj_right s).mp heq.symm

/-- Splitting witness for lifting a two-component hypersequent match back to distinct labels. -/
theorem exists_two_labels_of_toHyperSeq_eq_cons_two {L : Type v} [DecidableEq L]
    {S : S5LabeledSeq P L} {s₁ s₂ : S5Seq P} {H : S5HyperSeq P}
    (h : S.toHyperSeq = s₁ ::ₘ s₂ ::ₘ H) :
    ∃ x ∈ S.labels, ∃ y ∈ S.labels, x ≠ y ∧ S.comp x = s₁ ∧ S.comp y = s₂ ∧
      ((S.labels.erase x).erase y).val.map S.comp = H := by
  obtain ⟨x, hx, hcomp₁, hrest⟩ := exists_label_of_toHyperSeq_eq_cons h
  obtain ⟨y, hy', hcomp₂⟩ := Multiset.mem_map.mp
    (hrest.symm ▸ Multiset.mem_cons_self s₂ H)
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy'
  refine ⟨x, hx, y, hy, hyx.symm, hcomp₁, hcomp₂, ?_⟩
  have heq := S.toHyperSeq_eq_cons_two hx hy hyx.symm
  rw [h, hcomp₁, hcomp₂] at heq
  exact (Multiset.cons_inj_right s₂).mp ((Multiset.cons_inj_right s₁).mp heq.symm)

/-- Backward rule-for-rule translation from $\mathsf{H(S5)}$ derivations to $\mathsf{L(S5)}$
derivations over any infinite label type `L`. -/
noncomputable def toL5Deriv {L : Type v} [DecidableEq L] [Infinite L] :
    ∀ {H : S5HyperSeq P}, H5Deriv H → ∀ (S : S5LabeledSeq P L), S.toHyperSeq = H → L5Deriv S
  | _, .id p Γ Δ _, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .id S _ hw.1 p Γ Δ hw.2.1
  | _, .botL Γ Δ _, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .botL S _ hw.1 Γ Δ hw.2.1
  | _, .orL A B Γ Δ _ d₁ d₂, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .orL S _ hw.1 A B Γ Δ hw.2.1 (d₁.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
      (d₂.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
  | _, .orR A B Γ Δ _ d, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .orR S _ hw.1 A B Γ Δ hw.2.1 (d.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
  | _, .andL A B Γ Δ _ d, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .andL S _ hw.1 A B Γ Δ hw.2.1 (d.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
  | _, .andR A B Γ Δ _ d₁ d₂, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .andR S _ hw.1 A B Γ Δ hw.2.1 (d₁.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
      (d₂.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
  | _, .impL A B Γ Δ _ d₁ d₂, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .impL S _ hw.1 A B Γ Δ hw.2.1 (d₁.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
      (d₂.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
  | _, .impR A B Γ Δ _ d, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .impR S _ hw.1 A B Γ Δ hw.2.1 (d.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
  | _, .boxR A Γ Δ _ d, S, hS =>
    let x := Classical.choose (exists_label_of_toHyperSeq_eq_cons hS)
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    let y := Classical.choose (Infinite.exists_notMem_finset S.labels)
    let hy := Classical.choose_spec (Infinite.exists_notMem_finset S.labels)
    .boxR S x y hw.1 hy A Γ Δ hw.2.1 (d.toL5Deriv ((S.update x (Γ, Δ)).insertLabel y (0, {A})) (by
      have hy' : y ∉ (S.update x (Γ, Δ)).labels := hy
      rw [S5LabeledSeq.toHyperSeq_insertLabel _ hy', S.toHyperSeq_update hw.1, hw.2.2]))
  | _, .boxL₁ A Γ Δ _ d, S, hS =>
    let hw := Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hS)
    .boxL₁ S _ hw.1 A Γ Δ hw.2.1 (d.toL5Deriv _ (by rw [S.toHyperSeq_update hw.1, hw.2.2]))
  | _, .boxL₂ A Γ₁ Δ₁ Γ₂ Δ₂ _ d, S, hS =>
    let hx := Classical.choose_spec (exists_two_labels_of_toHyperSeq_eq_cons_two hS)
    let hy := Classical.choose_spec hx.2
    .boxL₂ S _ _ hx.1 hy.1 hy.2.1 A Γ₁ Δ₁ Γ₂ Δ₂ hy.2.2.1 hy.2.2.2.1 (d.toL5Deriv _ (by
      rw [S.toHyperSeq_update_two hx.1 hy.1 hy.2.1]
      exact congrArg₂ (· ::ₘ ·) hy.2.2.1 (congrArg _ hy.2.2.2.2)))

/-- The backward translation `H5Deriv.toL5Deriv` strictly preserves derivation height. -/
theorem height_toL5Deriv {L : Type v} [DecidableEq L] [Infinite L] {H : S5HyperSeq P}
    (d : H5Deriv H) (S : S5LabeledSeq P L) (hS : S.toHyperSeq = H) :
    (d.toL5Deriv S hS).height = d.height := by
  induction d generalizing S <;> simp only [toL5Deriv, L5Deriv.height, H5Deriv.height, *]

/-- The backward translation `H5Deriv.toL5Deriv` strictly preserves the rule-tree skeleton. -/
theorem skeleton_toL5Deriv {L : Type v} [DecidableEq L] [Infinite L] {H : S5HyperSeq P}
    (d : H5Deriv H) (S : S5LabeledSeq P L) (hS : S.toHyperSeq = H) :
    (d.toL5Deriv S hS).skeleton = d.skeleton := by
  induction d generalizing S <;> simp only [toL5Deriv, L5Deriv.skeleton, H5Deriv.skeleton, *]

private theorem cast_unary_rule {s₁ s₂ : S5Seq P} {H' H : S5HyperSeq P}
    (f : ∀ G : S5HyperSeq P, H5Deriv (s₁ ::ₘ G) → H5Deriv (s₂ ::ₘ G))
    (hH : H' = H) (heq : s₂ ::ₘ H' = s₂ ::ₘ H) {X : S5HyperSeq P}
    (h1 : X = s₁ ::ₘ H') (h2 : X = s₁ ::ₘ H) (dx : H5Deriv X) (d : H5Deriv (s₁ ::ₘ H))
    (hd : dx.cast h2 = d) : (f H' (dx.cast h1)).cast heq = f H d := by
  subst hH; simpa only [cast_rfl] using congrArg (f H') hd

private theorem cast_binary_rule {s₁ s₂ s₃ : S5Seq P} {H' H : S5HyperSeq P}
    (f : ∀ G : S5HyperSeq P, H5Deriv (s₁ ::ₘ G) → H5Deriv (s₂ ::ₘ G) → H5Deriv (s₃ ::ₘ G))
    (hH : H' = H) (heq : s₃ ::ₘ H' = s₃ ::ₘ H) {X₁ X₂ : S5HyperSeq P}
    (h1a : X₁ = s₁ ::ₘ H') (h2a : X₁ = s₁ ::ₘ H)
    (h1b : X₂ = s₂ ::ₘ H') (h2b : X₂ = s₂ ::ₘ H)
    (dx₁ : H5Deriv X₁) (dx₂ : H5Deriv X₂)
    {d₁ : H5Deriv (s₁ ::ₘ H)} {d₂ : H5Deriv (s₂ ::ₘ H)}
    (hd₁ : dx₁.cast h2a = d₁) (hd₂ : dx₂.cast h2b = d₂) :
    (f H' (dx₁.cast h1a) (dx₂.cast h1b)).cast heq = f H d₁ d₂ := by
  subst hH; simpa only [cast_rfl] using congrArg₂ (f H') hd₁ hd₂

/-- Translating an $\mathsf{H(S5)}$ derivation to $\mathsf{L(S5)}$ and back to $\mathsf{H(S5)}$
recovers the exact original derivation tree. -/
theorem toH5Deriv_toL5Deriv {L : Type v} [DecidableEq L] [Infinite L] {H : S5HyperSeq P}
    (d : H5Deriv H) (S : S5LabeledSeq P L) (hS : S.toHyperSeq = H) :
    (d.toL5Deriv S hS).toH5Deriv.cast hS = d := by
  have h1s : ∀ {S₀ : S5LabeledSeq P L} {s : S5Seq P} {G : S5HyperSeq P}
      (hs : S₀.toHyperSeq = s ::ₘ G),
      (S₀.labels.erase (Classical.choose (exists_label_of_toHyperSeq_eq_cons hs))).val.map S₀.comp =
        G := fun hs ↦ (Classical.choose_spec (exists_label_of_toHyperSeq_eq_cons hs)).2.2
  induction d generalizing S with
  | id p Γ Δ H =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    have hid : ∀ {H'} (h : H' = H) (heq : (.atom p ::ₘ Γ, .atom p ::ₘ Δ) ::ₘ H' = _),
        (H5Deriv.id p Γ Δ H').cast heq = H5Deriv.id p Γ Δ H := by intro _ h _; subst h; rfl
    exact hid (h1s hS) _
  | botL Γ Δ H =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    have hbot : ∀ {H'} (h : H' = H) (heq : (.bot ::ₘ Γ, Δ) ::ₘ H' = _),
        (H5Deriv.botL Γ Δ H').cast heq = H5Deriv.botL Γ Δ H := by intro _ h _; subst h; rfl
    exact hbot (h1s hS) _
  | orL A B Γ Δ H d₁ d₂ ih₁ ih₂ =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    exact cast_binary_rule (H5Deriv.orL A B Γ Δ) (h1s hS) _ _ _ _ _ _ _ (ih₁ _ _) (ih₂ _ _)
  | orR A B Γ Δ _ d ih =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    exact cast_unary_rule (H5Deriv.orR A B Γ Δ) (h1s hS) _ _ _ _ d (ih _ _)
  | andL A B Γ Δ _ d ih =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    exact cast_unary_rule (H5Deriv.andL A B Γ Δ) (h1s hS) _ _ _ _ d (ih _ _)
  | andR A B Γ Δ H d₁ d₂ ih₁ ih₂ =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    exact cast_binary_rule (H5Deriv.andR A B Γ Δ) (h1s hS) _ _ _ _ _ _ _ (ih₁ _ _) (ih₂ _ _)
  | impL A B Γ Δ H d₁ d₂ ih₁ ih₂ =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    exact cast_binary_rule (H5Deriv.impL A B Γ Δ) (h1s hS) _ _ _ _ _ _ _ (ih₁ _ _) (ih₂ _ _)
  | impR A B Γ Δ _ d ih =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    exact cast_unary_rule (H5Deriv.impR A B Γ Δ) (h1s hS) _ _ _ _ d (ih _ _)
  | boxR A Γ Δ H d ih =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    have hbox : ∀ {H'} (h : H' = H) (heq : (Γ, A.box ::ₘ Δ) ::ₘ H' = _) {X}
        (h1 : X = (0, {A}) ::ₘ (Γ, Δ) ::ₘ H') (h2 : X = (0, {A}) ::ₘ (Γ, Δ) ::ₘ H)
        (dx : H5Deriv X), dx.cast h2 = d →
        (H5Deriv.boxR A Γ Δ H' (dx.cast h1)).cast heq = H5Deriv.boxR A Γ Δ H d := by
      intro H' h _ _ _ _ dx hd; subst h
      simpa only [cast_rfl] using congrArg (H5Deriv.boxR A Γ Δ H') hd
    exact hbox (h1s hS) _ _ _ _ (ih _ _)
  | boxL₁ A Γ Δ _ d ih =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    exact cast_unary_rule (H5Deriv.boxL₁ A Γ Δ) (h1s hS) _ _ _ _ d (ih _ _)
  | boxL₂ A Γ₁ Δ₁ Γ₂ Δ₂ H d ih =>
    simp only [toL5Deriv, L5Deriv.toH5Deriv, cast_cast]
    have hy := Classical.choose_spec
      (Classical.choose_spec (exists_two_labels_of_toHyperSeq_eq_cons_two hS)).2
    have htwo : ∀ {H'} (h : H' = H) (heq : (A.box ::ₘ Γ₁, Δ₁) ::ₘ (Γ₂, Δ₂) ::ₘ H' = _) {X}
        (h1 : X = (A.box ::ₘ Γ₁, Δ₁) ::ₘ (A ::ₘ Γ₂, Δ₂) ::ₘ H')
        (h2 : X = (A.box ::ₘ Γ₁, Δ₁) ::ₘ (A ::ₘ Γ₂, Δ₂) ::ₘ H) (dx : H5Deriv X), dx.cast h2 = d →
        (H5Deriv.boxL₂ A Γ₁ Δ₁ Γ₂ Δ₂ H' (dx.cast h1)).cast heq =
          H5Deriv.boxL₂ A Γ₁ Δ₁ Γ₂ Δ₂ H d := by
      intro H' h _ _ _ _ dx hd; subst h
      simpa only [cast_rfl] using congrArg (H5Deriv.boxL₂ A Γ₁ Δ₁ Γ₂ Δ₂ H') hd
    exact htwo hy.2.2.2.2 _ _ _ _ (ih _ _)

/-- Round-tripping an $\mathsf{L(S5)}$ derivation through $\mathsf{H(S5)}$ and back preserves its
exact rule-tree skeleton (up to choice of fresh labels). -/
theorem skeleton_toL5Deriv_toH5Deriv {L : Type v} [DecidableEq L] [Infinite L]
    {S : S5LabeledSeq P L} (d : L5Deriv S) :
    (d.toH5Deriv.toL5Deriv S rfl).skeleton = d.skeleton := by
  rw [skeleton_toL5Deriv, skeleton_toH5Deriv]

/-- Simplified-model validity of a Gentzen sequent $\Gamma \Rightarrow \Delta$ at a world $w$. -/
def seqHoldsAt {W : Type w} (V : P → Set W) (w : W) (s : S5Seq P) : Prop :=
  (∀ A ∈ s.1, A.SimplifiedSatisfies V w) → ∃ B ∈ s.2, B.SimplifiedSatisfies V w

/-- Definitional expansion of `H5Deriv.seqHoldsAt`. -/
lemma seqHoldsAt_def {W : Type w} (V : P → Set W) (w : W) (s : S5Seq P) :
    seqHoldsAt V w s =
      ((∀ A ∈ s.1, A.SimplifiedSatisfies V w) → ∃ B ∈ s.2, B.SimplifiedSatisfies V w) := by rfl

/-- Unfolding characterization of `H5Deriv.seqHoldsAt`. -/
@[grind =]
theorem seqHoldsAt_iff {W : Type w} {V : P → Set W} {w : W} {s : S5Seq P} :
    seqHoldsAt V w s ↔
      ((∀ A ∈ s.1, A.SimplifiedSatisfies V w) → ∃ B ∈ s.2, B.SimplifiedSatisfies V w) := Iff.rfl

/-- Semantic soundness of left negation on Gentzen sequents for derived negation `S5Formula.neg`. -/
theorem seqHoldsAt_negL {W : Type w} {V : P → Set W} {w : W} {A : S5Formula P}
    {Γ Δ : Multiset (S5Formula P)} (h : seqHoldsAt V w (Γ, A ::ₘ Δ)) :
    seqHoldsAt V w (A.neg ::ₘ Γ, Δ) := by
  intro hΓ
  have hNeg : ¬ A.SimplifiedSatisfies V w :=
    S5Formula.simplifiedSatisfies_neg.mp (hΓ A.neg (Multiset.mem_cons_self _ _))
  obtain ⟨B, hB, hBw⟩ := h fun C hC ↦ hΓ C (Multiset.mem_cons_of_mem hC)
  rcases Multiset.mem_cons.mp hB with hBA | hBΔ
  · exact False.elim (hNeg (hBA ▸ hBw))
  · exact ⟨B, hBΔ, hBw⟩

/-- Semantic soundness of right negation on Gentzen sequents for derived negation
`S5Formula.neg`. -/
theorem seqHoldsAt_negR {W : Type w} {V : P → Set W} {w : W} {A : S5Formula P}
    {Γ Δ : Multiset (S5Formula P)} (h : seqHoldsAt V w (A ::ₘ Γ, Δ)) :
    seqHoldsAt V w (Γ, A.neg ::ₘ Δ) := by
  classical
  intro hΓ
  by_cases hA : A.SimplifiedSatisfies V w
  · obtain ⟨B, hB, hBw⟩ := h fun C hC ↦ by
      rcases Multiset.mem_cons.mp hC with hCA | hCΓ
      exacts [hCA ▸ hA, hΓ C hCΓ]
    exact ⟨B, Multiset.mem_cons_of_mem hB, hBw⟩
  · exact ⟨A.neg, Multiset.mem_cons_self _ _, S5Formula.simplifiedSatisfies_neg.mpr hA⟩

/-- Semantic soundness of left disjunction `(\lor_l)` on Gentzen sequents. -/
theorem seqHoldsAt_orL {W : Type w} {V : P → Set W} {w : W} {A B : S5Formula P}
    {Γ Δ : Multiset (S5Formula P)} (h₁ : seqHoldsAt V w (A ::ₘ Γ, Δ))
    (h₂ : seqHoldsAt V w (B ::ₘ Γ, Δ)) : seqHoldsAt V w (A.or B ::ₘ Γ, Δ) := by
  intro hΓ
  have hΓ' : ∀ C ∈ Γ, C.SimplifiedSatisfies V w := fun C hC ↦ hΓ C (Multiset.mem_cons_of_mem hC)
  rcases hΓ (A.or B) (Multiset.mem_cons_self _ _) with hA | hB
  · exact h₁ fun C hC ↦ (Multiset.mem_cons.mp hC).elim (· ▸ hA) (hΓ' C)
  · exact h₂ fun C hC ↦ (Multiset.mem_cons.mp hC).elim (· ▸ hB) (hΓ' C)

/-- Semantic soundness of right disjunction `(\lor_r)` on Gentzen sequents. -/
theorem seqHoldsAt_orR {W : Type w} {V : P → Set W} {w : W} {A B : S5Formula P}
    {Γ Δ : Multiset (S5Formula P)} (h : seqHoldsAt V w (Γ, A ::ₘ B ::ₘ Δ)) :
    seqHoldsAt V w (Γ, A.or B ::ₘ Δ) := by
  intro hΓ
  obtain ⟨C, hC, hCw⟩ := h hΓ
  rcases Multiset.mem_cons.mp hC with hCA | hC₁
  · exact ⟨A.or B, Multiset.mem_cons_self _ _, Or.inl (hCA ▸ hCw)⟩
  · rcases Multiset.mem_cons.mp hC₁ with hCB | hC₂
    · exact ⟨A.or B, Multiset.mem_cons_self _ _, Or.inr (hCB ▸ hCw)⟩
    · exact ⟨C, Multiset.mem_cons_of_mem hC₂, hCw⟩

/-- Semantic soundness of left conjunction `(\land_l)` on Gentzen sequents. -/
theorem seqHoldsAt_andL {W : Type w} {V : P → Set W} {w : W} {A B : S5Formula P}
    {Γ Δ : Multiset (S5Formula P)} (h : seqHoldsAt V w (A ::ₘ B ::ₘ Γ, Δ)) :
    seqHoldsAt V w (A.and B ::ₘ Γ, Δ) := by
  intro hΓ
  obtain ⟨hA, hB⟩ := hΓ (A.and B) (Multiset.mem_cons_self _ _)
  exact h fun C hC ↦ (Multiset.mem_cons.mp hC).elim (· ▸ hA) fun hC₁ ↦
    (Multiset.mem_cons.mp hC₁).elim (· ▸ hB) (fun hC₂ ↦ hΓ C (Multiset.mem_cons_of_mem hC₂))

/-- Semantic soundness of right conjunction `(\land_r)` on Gentzen sequents. -/
theorem seqHoldsAt_andR {W : Type w} {V : P → Set W} {w : W} {A B : S5Formula P}
    {Γ Δ : Multiset (S5Formula P)} (h₁ : seqHoldsAt V w (Γ, A ::ₘ Δ))
    (h₂ : seqHoldsAt V w (Γ, B ::ₘ Δ)) : seqHoldsAt V w (Γ, A.and B ::ₘ Δ) := by
  intro hΓ
  obtain ⟨C, hC, hCw⟩ := h₁ hΓ
  rcases Multiset.mem_cons.mp hC with hCA | hC₁
  · obtain ⟨D, hD, hDw⟩ := h₂ hΓ
    rcases Multiset.mem_cons.mp hD with hDB | hD₁
    · exact ⟨A.and B, Multiset.mem_cons_self _ _, hCA ▸ hCw, hDB ▸ hDw⟩
    · exact ⟨D, Multiset.mem_cons_of_mem hD₁, hDw⟩
  · exact ⟨C, Multiset.mem_cons_of_mem hC₁, hCw⟩

/-- Semantic soundness of left implication `(→L)` on Gentzen sequents. -/
theorem seqHoldsAt_impL {W : Type w} {V : P → Set W} {w : W} {A B : S5Formula P}
    {Γ Δ : Multiset (S5Formula P)} (h₁ : seqHoldsAt V w (Γ, A ::ₘ Δ))
    (h₂ : seqHoldsAt V w (B ::ₘ Γ, Δ)) : seqHoldsAt V w (A.imp B ::ₘ Γ, Δ) := by
  intro hΓ
  obtain ⟨C, hC, hCw⟩ := h₁ fun D hD ↦ hΓ D (Multiset.mem_cons_of_mem hD)
  rcases Multiset.mem_cons.mp hC with hCA | hCΔ
  · exact h₂ fun D hD ↦ by
      rcases Multiset.mem_cons.mp hD with hDB | hDΓ
      · exact hDB ▸ hΓ (A.imp B) (Multiset.mem_cons_self _ _) (hCA ▸ hCw)
      · exact hΓ D (Multiset.mem_cons_of_mem hDΓ)
  · exact ⟨C, hCΔ, hCw⟩

/-- Semantic soundness of right implication `(→R)` on Gentzen sequents. -/
theorem seqHoldsAt_impR {W : Type w} {V : P → Set W} {w : W} {A B : S5Formula P}
    {Γ Δ : Multiset (S5Formula P)} (h : seqHoldsAt V w (A ::ₘ Γ, B ::ₘ Δ)) :
    seqHoldsAt V w (Γ, A.imp B ::ₘ Δ) := by
  classical
  intro hΓ
  by_cases hA : A.SimplifiedSatisfies V w
  · obtain ⟨C, hC, hCw⟩ := h fun D hD ↦ by
      rcases Multiset.mem_cons.mp hD with hDA | hDΓ
      exacts [hDA ▸ hA, hΓ D hDΓ]
    rcases Multiset.mem_cons.mp hC with hCB | hCΔ
    · exact ⟨A.imp B, Multiset.mem_cons_self _ _, fun _ ↦ hCB ▸ hCw⟩
    · exact ⟨C, Multiset.mem_cons_of_mem hCΔ, hCw⟩
  · exact ⟨A.imp B, Multiset.mem_cons_self _ _, fun h' ↦ False.elim (hA h')⟩

private theorem lift_hyper_unary {W : Type w} {V : P → Set W} (s₁ s₂ : S5Seq P)
    {H : S5HyperSeq P} (f : ∀ w : W, seqHoldsAt V w s₁ → seqHoldsAt V w s₂)
    (ih : ∃ s ∈ s₁ ::ₘ H, ∀ w : W, seqHoldsAt V w s) :
    ∃ s ∈ s₂ ::ₘ H, ∀ w : W, seqHoldsAt V w s := by
  obtain ⟨s, hs, hv⟩ := ih
  rcases Multiset.mem_cons.mp hs with rfl | hsH
  · exact ⟨s₂, Multiset.mem_cons_self _ _, fun w ↦ f w (hv w)⟩
  · exact ⟨s, Multiset.mem_cons_of_mem hsH, hv⟩

private theorem lift_hyper_binary {W : Type w} {V : P → Set W} (s₁ s₂ s₃ : S5Seq P)
    {H : S5HyperSeq P}
    (f : ∀ w : W, seqHoldsAt V w s₁ → seqHoldsAt V w s₂ → seqHoldsAt V w s₃)
    (ih₁ : ∃ s ∈ s₁ ::ₘ H, ∀ w : W, seqHoldsAt V w s)
    (ih₂ : ∃ s ∈ s₂ ::ₘ H, ∀ w : W, seqHoldsAt V w s) :
    ∃ s ∈ s₃ ::ₘ H, ∀ w : W, seqHoldsAt V w s := by
  obtain ⟨t₁, ht₁, hv₁⟩ := ih₁
  rcases Multiset.mem_cons.mp ht₁ with rfl | ht₁H
  · obtain ⟨t₂, ht₂, hv₂⟩ := ih₂
    rcases Multiset.mem_cons.mp ht₂ with rfl | ht₂H
    · exact ⟨s₃, Multiset.mem_cons_self _ _, fun w ↦ f w (hv₁ w) (hv₂ w)⟩
    · exact ⟨t₂, Multiset.mem_cons_of_mem ht₂H, hv₂⟩
  · exact ⟨t₁, Multiset.mem_cons_of_mem ht₁H, hv₁⟩

/-- Soundness of $\mathsf{H(S5)}$ with respect to simplified $\mathsf{S5}$ semantics. -/
theorem sound {H : S5HyperSeq P} (d : H5Deriv H) :
    ∀ (W : Type w) (V : P → Set W), ∃ s ∈ H, ∀ w : W, seqHoldsAt V w s := by
  intro W V
  classical
  induction d with
  | id p Γ Δ _ =>
    exact ⟨_, Multiset.mem_cons_self _ _,
      fun _ hΓ ↦ ⟨.atom p, Multiset.mem_cons_self _ _, hΓ _ (Multiset.mem_cons_self _ _)⟩⟩
  | botL Γ Δ _ =>
    exact ⟨_, Multiset.mem_cons_self _ _,
      fun _ hΓ ↦ False.elim (hΓ _ (Multiset.mem_cons_self _ _))⟩
  | orL _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact lift_hyper_binary _ _ _ (fun _ ↦ seqHoldsAt_orL) ih₁ ih₂
  | orR _ _ _ _ _ _ ih => exact lift_hyper_unary _ _ (fun _ ↦ seqHoldsAt_orR) ih
  | andL _ _ _ _ _ _ ih => exact lift_hyper_unary _ _ (fun _ ↦ seqHoldsAt_andL) ih
  | andR _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact lift_hyper_binary _ _ _ (fun _ ↦ seqHoldsAt_andR) ih₁ ih₂
  | impL _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact lift_hyper_binary _ _ _ (fun _ ↦ seqHoldsAt_impL) ih₁ ih₂
  | impR _ _ _ _ _ _ ih => exact lift_hyper_unary _ _ (fun _ ↦ seqHoldsAt_impR) ih
  | boxR A Γ Δ _ _ ih =>
    obtain ⟨s, hs, hv⟩ := ih
    rcases Multiset.mem_cons.mp hs with rfl | hs'
    · refine ⟨(Γ, A.box ::ₘ Δ), Multiset.mem_cons_self _ _,
        fun _ _ ↦ ⟨A.box, Multiset.mem_cons_self _ _, fun u ↦ ?_⟩⟩
      obtain ⟨B, hB, hBu⟩ := hv u (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
      rw [Multiset.mem_singleton] at hB
      exact hB ▸ hBu
    · rcases Multiset.mem_cons.mp hs' with rfl | hsH
      · refine ⟨(Γ, A.box ::ₘ Δ), Multiset.mem_cons_self _ _, fun w hΓ ↦ ?_⟩
        obtain ⟨B, hB, hBw⟩ := hv w hΓ
        exact ⟨B, Multiset.mem_cons_of_mem hB, hBw⟩
      · exact ⟨s, Multiset.mem_cons_of_mem hsH, hv⟩
  | boxL₁ A Γ Δ _ _ ih =>
    refine lift_hyper_unary (A ::ₘ A.box ::ₘ Γ, Δ) (A.box ::ₘ Γ, Δ)
      (fun w hv hΓ ↦ hv fun C hC ↦ ?_) ih
    rcases Multiset.mem_cons.mp hC with hCA | hC'
    · exact hCA ▸ (hΓ A.box (Multiset.mem_cons_self _ _) w)
    · exact hΓ C hC'
  | boxL₂ A Γ₁ Δ₁ Γ₂ Δ₂ _ _ ih =>
    obtain ⟨s, hs, hv⟩ := ih
    rcases Multiset.mem_cons.mp hs with rfl | hs'
    · exact ⟨(A.box ::ₘ Γ₁, Δ₁), Multiset.mem_cons_self _ _, hv⟩
    · rcases Multiset.mem_cons.mp hs' with rfl | hsH
      · by_cases hA : ∀ u : W, A.SimplifiedSatisfies V u
        · exact ⟨(Γ₂, Δ₂), Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
            fun w hΓ₂ ↦ hv w fun C hC ↦ by
              rcases Multiset.mem_cons.mp hC with hCA | hC'
              exacts [hCA ▸ hA w, hΓ₂ C hC']⟩
        · exact ⟨(A.box ::ₘ Γ₁, Δ₁), Multiset.mem_cons_self _ _,
            fun _ hΓ₁ ↦ False.elim (hA (hΓ₁ A.box (Multiset.mem_cons_self _ _)))⟩
      · exact ⟨s, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hsH), hv⟩

/-- Soundness of $\mathsf{H(S5)}$ for single-formula derivations. -/
theorem sound_formula {A : S5Formula P} (d : H5Deriv {(0, {A})}) :
    S5Formula.IsS5Valid.{u, w} A := by
  rw [S5Formula.isS5Valid_iff_simplifiedValid, S5Formula.simplifiedValid_iff]
  intro W _ V w
  obtain ⟨s, hs, hvalid⟩ := d.sound W V
  rw [Multiset.mem_singleton] at hs
  subst hs
  obtain ⟨B, hB, hBw⟩ := hvalid w (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
  rw [Multiset.mem_singleton] at hB
  exact hB ▸ hBw

/-- Worked example for axiom $5$: $\Rightarrow \neg\Box p \to \Box\neg\Box p$ in
$\mathsf{H(S5)}$ (`main_BSL.tex`, commented-out Example at lines 2233–2271, adapted using `impL`,
`impR`, and `botL` for $\neg A := A \to \bot$). -/
def axiomFiveExample (p : P) :
    H5Deriv {(0, {(S5Formula.atom p).box.neg.imp (S5Formula.atom p).box.neg.box})} :=
  let P₀ : S5Formula P := .atom p
  .impR P₀.box.neg P₀.box.neg.box 0 0 0 <|
  H5Deriv.cast (by simp only [S5Formula.neg_def]; rfl) <|
  .impL P₀.box .bot 0 {P₀.box.neg.box} 0
    (.boxR P₀ 0 {P₀.box.neg.box} 0 <| H5Deriv.cast (Multiset.cons_swap _ _ _) <|
      .boxR P₀.box.neg 0 0 {(0, {P₀})} <|
      H5Deriv.cast (by simp only [S5Formula.neg_def]; rfl) <|
      .impR P₀.box .bot 0 0 ((0, 0) ::ₘ {(0, {P₀})}) <|
      H5Deriv.cast (congrArg (((P₀.box ::ₘ 0, {S5Formula.bot}) : S5Seq P) ::ₘ ·)
        (Multiset.cons_swap ((0, {P₀}) : S5Seq P) (0, 0) 0)) <|
      .boxL₂ P₀ 0 {S5Formula.bot} 0 {P₀} {(0, 0)} <|
      H5Deriv.cast (Multiset.cons_swap _ _ _) <| .id p 0 0 _)
    (.botL 0 {P₀.box.neg.box} 0)

end H5Deriv

namespace L5Deriv

variable {P : Type u} {L : Type v} [DecidableEq L]

/-- Soundness of $\mathsf{L(S5)}$ with respect to simplified $\mathsf{S5}$ semantics. -/
theorem sound {S : S5LabeledSeq P L} (d : L5Deriv S) :
    ∀ (W : Type w) (V : P → Set W),
      ∃ s ∈ S.toHyperSeq, ∀ w : W, H5Deriv.seqHoldsAt V w s := d.toH5Deriv.sound

/-- Worked example for axiom $5$ in $\mathsf{L(S5)}$ using labels `0, 1, 2 : ℕ`. -/
def axiomFiveExample (p : P) :
    L5Deriv (P := P) (L := ℕ) ⟨{0}, Function.update (fun _ ↦ (0, 0)) 0
      (0, {(S5Formula.atom p).box.neg.imp (S5Formula.atom p).box.neg.box})⟩ := by
  let P₀ : S5Formula P := .atom p
  let S₀ : S5LabeledSeq P ℕ :=
    ⟨{0}, Function.update (fun _ ↦ (0, 0)) 0 (0, {P₀.box.neg.imp P₀.box.neg.box})⟩
  let S₁ := S₀.update 0 ({P₀.box.neg}, {P₀.box.neg.box})
  let S₂ := S₁.update 0 (0, P₀.box ::ₘ {P₀.box.neg.box})
  let S₃ := (S₂.update 0 (0, {P₀.box.neg.box})).insertLabel 1 (0, {P₀})
  let S₄ := (S₃.update 0 (0, 0)).insertLabel 2 (0, {P₀.box.neg})
  let S₅ := S₄.update 2 ({P₀.box}, {S5Formula.bot})
  let S₆ := S₅.update 1 ({P₀}, {P₀})
  let S₁b := S₁.update 0 ({S5Formula.bot}, {P₀.box.neg.box})
  exact .impR S₀ 0 (by simp [S₀]) P₀.box.neg P₀.box.neg.box 0 0 (by simp [S₀]) <|
    .impL S₁ 0 (by simp [S₁, S₀]) P₀.box .bot 0 {P₀.box.neg.box}
      (by simp [S₁, S5Formula.neg_def])
      (.boxR S₂ 0 1 (by simp [S₂, S₁, S₀]) (by simp [S₂, S₁, S₀]) P₀ 0 {P₀.box.neg.box}
        (by simp [S₂]) <|
      .boxR S₃ 0 2 (by simp [S₃, S₂, S₁, S₀]) (by simp [S₃, S₂, S₁, S₀]) P₀.box.neg 0 0
        (by simp [S₃, S5LabeledSeq.comp_insertLabel_of_ne]) <|
      .impR S₄ 2 (by simp [S₄, S₃, S₂, S₁, S₀]) P₀.box .bot 0 0 (by simp [S₄, S5Formula.neg_def]) <|
      .boxL₂ S₅ 2 1 (by simp [S₅, S₄, S₃, S₂, S₁, S₀]) (by simp [S₅, S₄, S₃, S₂, S₁, S₀])
        (by decide) P₀ 0 {S5Formula.bot} 0 {P₀} (by simp [S₅])
        (by simp [S₅, S₄, S₃, S5LabeledSeq.comp_update_of_ne,
          S5LabeledSeq.comp_insertLabel_of_ne]) <|
      .id S₆ 1 (by simp [S₆, S₅, S₄, S₃, S₂, S₁, S₀]) p 0 0 (by simp [S₆, P₀]))
      (.botL S₁b 0 (by simp [S₁b, S₁, S₀]) 0 {P₀.box.neg.box} (by simp [S₁b]))

/-- The translated $\mathsf{L(S5)}$ example derivation has the same height (8) as in
$\mathsf{H(S5)}$. -/
theorem axiomFiveExample_height_eq (p : P) :
    (L5Deriv.axiomFiveExample p).toH5Deriv.height = (H5Deriv.axiomFiveExample p).height := by
  rw [H5Deriv.height_toH5Deriv]
  simp [L5Deriv.axiomFiveExample, H5Deriv.axiomFiveExample]

/-- The $\mathsf{L(S5)}$ and $\mathsf{H(S5)}$ example derivations of axiom $5$ share the exact
same rule-tree skeleton. -/
theorem axiomFiveExample_skeleton_eq (p : P) :
    (L5Deriv.axiomFiveExample p).skeleton = (H5Deriv.axiomFiveExample p).skeleton := by
  simp [L5Deriv.axiomFiveExample, H5Deriv.axiomFiveExample]

end L5Deriv

section FormulaTranslation

variable {P : Type u} {W : Type w}

/-- Formula interpretation $\tau(\Gamma \Rightarrow \Delta) = \bigwedge \Gamma \to \bigvee \Delta$
of a Gentzen sequent over `S5Formula P` (`main_BSL.tex:4351`). -/
noncomputable def s5SeqFormula (s : S5Seq P) : S5Formula P :=
  (S5Formula.listAnd s.1.toList).imp (S5Formula.listOr s.2.toList)

/-- Definitional expansion of `s5SeqFormula`. -/
lemma s5SeqFormula_def (s : S5Seq P) :
    s5SeqFormula s = (S5Formula.listAnd s.1.toList).imp (S5Formula.listOr s.2.toList) := by
  rfl

/-- Simplified $\mathsf{S5}$ satisfaction of `s5SeqFormula` coincides with `H5Deriv.seqHoldsAt`. -/
@[simp, grind =]
theorem simplifiedSatisfies_s5SeqFormula_iff (V : P → Set W) (w : W) (s : S5Seq P) :
    (s5SeqFormula s).SimplifiedSatisfies V w ↔ H5Deriv.seqHoldsAt V w s := by
  simp [s5SeqFormula_def, H5Deriv.seqHoldsAt_iff]

/-- Section 4.1 hypersequent formula translation
$\tau(\Gamma_1 \Rightarrow \Delta_1 \mid \cdots \mid \Gamma_n \Rightarrow \Delta_n) =
\Box(\bigwedge \Gamma_1 \to \bigvee \Delta_1) \lor \cdots \lor
\Box(\bigwedge \Gamma_n \to \bigvee \Delta_n)$ (`main_BSL.tex:4353`). -/
noncomputable def hyperSeqFormula (H : S5HyperSeq P) : S5Formula P :=
  S5Formula.listOr (H.toList.map fun s ↦ (s5SeqFormula s).box)

/-- Definitional expansion of `hyperSeqFormula`. -/
lemma hyperSeqFormula_def (H : S5HyperSeq P) :
    hyperSeqFormula H = S5Formula.listOr (H.toList.map fun s ↦ (s5SeqFormula s).box) := by rfl

/-- Semantic equivalence of the Section 4.1 hypersequent formula translation $\tau$ with
simplified $\mathsf{S5}$ hypersequent validity. -/
@[simp, grind =]
theorem simplifiedSatisfies_hyperSeqFormula_iff (V : P → Set W) (w : W) (H : S5HyperSeq P) :
    (hyperSeqFormula H).SimplifiedSatisfies V w ↔
      ∃ s ∈ H, ∀ u : W, H5Deriv.seqHoldsAt V u s := by
  simp [hyperSeqFormula_def]

/-- A hypersequent's formula translation `hyperSeqFormula H` is $\mathsf{S5}$-valid iff $H$
holds in every nonempty simplified $\mathsf{S5}$ model. -/
theorem isS5Valid_hyperSeqFormula_iff (H : S5HyperSeq P) :
    S5Formula.IsS5Valid.{u, w} (hyperSeqFormula H) ↔
      ∀ (W : Type w) [Nonempty W] (V : P → Set W),
        ∃ s ∈ H, ∀ u : W, H5Deriv.seqHoldsAt V u s := by
  rw [S5Formula.isS5Valid_iff_simplifiedValid, S5Formula.simplifiedValid_iff]
  constructor
  · intro h W _ V
    obtain ⟨w⟩ := ‹Nonempty W›
    exact (simplifiedSatisfies_hyperSeqFormula_iff V w H).mp (h W V w)
  · intro h W _ V w
    exact (simplifiedSatisfies_hyperSeqFormula_iff V w H).mpr (h W V)

/-- Every hypersequent derivable in $\mathsf{H(S5)}$ has an $\mathsf{S5}$-valid formula
translation under `hyperSeqFormula`. -/
theorem H5Deriv.sound_hyperSeqFormula {H : S5HyperSeq P} (d : H5Deriv H) :
    S5Formula.IsS5Valid.{u, w} (hyperSeqFormula H) :=
  (isS5Valid_hyperSeqFormula_iff H).mpr fun W _ V ↦ d.sound W V

/-- Every labeled sequent derivable in $\mathsf{L(S5)}$ has an $\mathsf{S5}$-valid hypersequent
formula translation. -/
theorem L5Deriv.sound_hyperSeqFormula {L : Type v} [DecidableEq L] {S : S5LabeledSeq P L}
    (d : L5Deriv S) : S5Formula.IsS5Valid.{u, w} (hyperSeqFormula S.toHyperSeq) :=
  d.toH5Deriv.sound_hyperSeqFormula

end FormulaTranslation

end Papers.arxiv_2312_03426
