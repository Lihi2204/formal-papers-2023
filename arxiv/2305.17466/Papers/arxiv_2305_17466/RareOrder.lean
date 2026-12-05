module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskiǐ, "Semiring
   identities in the semigroup $B_0$", arXiv:2305.17466v1, https://arxiv.org/abs/2305.17466v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17466.SigmaCalculus

/-!
# Precedence Quasiorder, Rare Letters, and the Poset $(R(\mathbf{p}), \xrightarrow{\mathbf{p}})$

This module formalizes the precedence relation $x \xrightarrow{\mathbf{p}} y$, the rare-letter
set $R(\mathbf{p})$, and Lemmas 2–4 from Section 2 of Vyacheslav Yu. Shaprynskiǐ, *Semiring
identities in the semigroup $B_0$* (`arXiv:2305.17466`).

We establish:
- **Lemma 2** (`\label{order}`): `Precedes p` is a preorder (`precedes_refl`, `precedes_trans`,
  `precedesPreorder`) whose restriction to `rareLetters p` is antisymmetric
  (`precedes_antisymm_of_isRare`), equipping `RarePoset p` with `PartialOrder`
  (`instPartialOrderRarePoset`);
- **Lemma 3** (`\label{squaring lemma}`): if $\mathbf{w}_1 \mathbf{w}_2 \mathbf{w}_3 \ge_{\Sigma}
  \mathbf{p}$ and $\mathbf{w}_2$ contains no rare letters of $\mathbf{p}$, then
  $\mathbf{p} \le_{\Sigma} \mathbf{w}_1 \mathbf{w}_2^{(2)} \mathbf{w}_3$ (`squaring_lemma`);
- **Lemma 4** (`\label{max chain}`): if $\mathbf{p}$ is non-degenerate ($R(\mathbf{p}) \ne
  \varnothing$) and $\mathbf{w} \ge_{\Sigma} \mathbf{p}$, then $R(\mathbf{p}) \cap c(\mathbf{w})$
  is a maximal chain in $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$
  (`rareLetters_inter_vars_isMaxChain`). When $(R(\mathbf{p}), \xrightarrow{\mathbf{p}})$ is
  itself a chain, it follows that $R(\mathbf{p}) \subseteq c(\mathbf{w})$
  (`rareLetters_subset_vars_of_isChain`).

## Main declarations

- `OccursBefore`, `Precedes`, `IsRare`, `rareLetters`, `IsDegenerate`, `RarePoset`.
- `precedes_trans`, `precedes_antisymm_of_isRare`, `instPartialOrderRarePoset` (Lemma 2).
- `squaring_lemma` (Lemma 3).
- `rareLetters_inter_vars_isMaxChain`, `rareLetters_subset_vars_of_isChain` (Lemma 4).

## Source correspondence

- Source: `main.tex` (`arXiv:2305.17466`).
- Precedence and rare letters (line 168): `OccursBefore`, `Precedes`, `IsRare`, `rareLetters`.
- Lemma 2 (`\label{order}`, lines 170–185): `precedes_trans`, `precedes_antisymm_of_isRare`.
- Lemma 3 (`\label{squaring lemma}`, lines 189–201): `squaring_lemma`.
- Lemma 4 (`\label{max chain}`, lines 205–240): `rareLetters_inter_vars_isMaxChain`,
  `rareLetters_subset_vars_of_isChain`.

## Formalization notes

None for the declarations in this module. Lemma 5's non-degeneracy repair is in
`PosetIntersection.lean`, and the refutations of general Lemma 6(3) and Theorem 1 are in
`Counterexample.lean`; see `Papers/arxiv-2305.17466/README.md` (`## Refuted Key Results` and
`## Formalization Notes`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2305_17466

open FirstOrder FirstOrder.Language AddIdempSemiring

section RareOrder

variable {α : Type u}

/-! ### Precedence Relation $\xrightarrow{\mathbf{p}}$, Rare Letters, and Lemmas 2–3 -/

/-- `OccursBefore w x y` holds when `w` splits as `l₁ ++ [x] ++ l₂ ++ [y] ++ l₃`. -/
def OccursBefore (w : FreeSemigroup α) (x y : α) : Prop :=
  ∃ l₁ l₂ l₃ : List α, w.toList = l₁ ++ [x] ++ l₂ ++ [y] ++ l₃

/-- Precedence quasiorder $x \xrightarrow{\mathbf{p}} y$ on letters: either $x = y$ or there is
a word $\mathbf{w} \ge_{\Sigma} \mathbf{p}$ in which an occurrence of $x$ precedes an occurrence
of $y$. -/
def Precedes (p : addIdempSemiring.Term α) (x y : α) : Prop :=
  x = y ∨ ∃ w : FreeSemigroup α, SigmaLe p w.toTerm ∧ OccursBefore w x y

/-- A letter $x \in c(\mathbf{p})$ is *rare in* $\mathbf{p}$ if $x$ occurs at most once in
every word $\mathbf{w} \ge_{\Sigma} \mathbf{p}$. -/
def IsRare [DecidableEq α] (p : addIdempSemiring.Term α) (x : α) : Prop :=
  x ∈ p.varFinset ∧ ∀ w : FreeSemigroup α, SigmaLe p w.toTerm → ¬ OccursBefore w x x

/-- The finite set $R(\mathbf{p})$ of rare letters in $\mathbf{p}$. -/
noncomputable def rareLetters [DecidableEq α] (p : addIdempSemiring.Term α) : Finset α := by
  classical exact p.varFinset.filter (IsRare p)

@[simp] theorem mem_rareLetters [DecidableEq α] {p : addIdempSemiring.Term α} {x : α} :
    x ∈ rareLetters p ↔ IsRare p x := by
  classical
  simp only [rareLetters, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- A polynomial $\mathbf{p}$ is *degenerate* if $R(\mathbf{p}) = \varnothing$. -/
def IsDegenerate [DecidableEq α] (p : addIdempSemiring.Term α) : Prop :=
  rareLetters p = ∅

/-- Definitional characterization of `IsDegenerate`. -/
theorem isDegenerate_def [DecidableEq α] (p : addIdempSemiring.Term α) :
    IsDegenerate p ↔ rareLetters p = ∅ := Iff.rfl

/-- Reflexivity of `Precedes p`. -/
@[refl] theorem precedes_refl (p : addIdempSemiring.Term α) (x : α) : Precedes p x x :=
  Or.inl rfl

/-- **Lemma 2(1)** (`\label{order}`): `Precedes p` is transitive. -/
theorem precedes_trans {p : addIdempSemiring.Term α} {x y z : α}
    (hxy : Precedes p x y) (hyz : Precedes p y z) : Precedes p x z := by
  rcases hxy with rfl | ⟨u, hu, u₁, u₂, u₃, hu_eq⟩
  · exact hyz
  · rcases hyz with rfl | ⟨v, hv, v₁, v₂, v₃, hv_eq⟩
    · exact Or.inr ⟨u, hu, u₁, u₂, u₃, hu_eq⟩
    · right
      have hu_wrap : u = FreeSemigroup.wrapList (u₁ ++ [x] ++ u₂) (FreeSemigroup.of y) u₃ :=
        FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hu_eq)
      have hv_wrap : v = FreeSemigroup.wrapList v₁ (FreeSemigroup.of y) (v₂ ++ [z] ++ v₃) :=
        FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hv_eq)
      let w := FreeSemigroup.wrapList (u₁ ++ [x] ++ u₂) (FreeSemigroup.of y) (v₂ ++ [z] ++ v₃)
      have hcross := sigmaLe_crossing_list (u₁ ++ [x] ++ u₂) (FreeSemigroup.of y) u₃ v₁
        (v₂ ++ [z] ++ v₃)
      refine ⟨w, sigmaLe_trans (sigmaLe_add_of_sigmaLe (hu_wrap ▸ hu) (hv_wrap ▸ hv)) hcross,
        u₁, u₂ ++ [y] ++ v₂, v₃, ?_⟩
      simp [w, List.append_assoc]

/-- `Preorder` instance induced by `Precedes p`. -/
@[instance_reducible] def precedesPreorder (p : addIdempSemiring.Term α) : Preorder α where
  le := Precedes p
  le_refl := precedes_refl p
  le_trans _ _ _ := precedes_trans

/-- **Lemma 2(2)** (`\label{order}`): If $x \in R(\mathbf{p})$, $x \xrightarrow{\mathbf{p}} y$,
and $y \xrightarrow{\mathbf{p}} x$, then $x = y$. -/
theorem precedes_antisymm_of_isRare [DecidableEq α] {p : addIdempSemiring.Term α} {x y : α}
    (hx : IsRare p x) (hxy : Precedes p x y) (hyx : Precedes p y x) : x = y := by
  by_contra hne
  rcases hxy with rfl | ⟨u, hu, u₁, u₂, u₃, hu_eq⟩
  · exact hne rfl
  · rcases hyx with rfl | ⟨v, hv, v₁, v₂, v₃, hv_eq⟩
    · exact hne rfl
    · have hu_wrap : u = FreeSemigroup.wrapList (u₁ ++ [x] ++ u₂) (FreeSemigroup.of y) u₃ :=
        FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hu_eq)
      have hv_wrap : v = FreeSemigroup.wrapList v₁ (FreeSemigroup.of y) (v₂ ++ [x] ++ v₃) :=
        FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hv_eq)
      let w := FreeSemigroup.wrapList (u₁ ++ [x] ++ u₂) (FreeSemigroup.of y) (v₂ ++ [x] ++ v₃)
      have hcross := sigmaLe_crossing_list (u₁ ++ [x] ++ u₂) (FreeSemigroup.of y) u₃ v₁
        (v₂ ++ [x] ++ v₃)
      exact hx.2 w (sigmaLe_trans (sigmaLe_add_of_sigmaLe (hu_wrap ▸ hu) (hv_wrap ▸ hv)) hcross)
        ⟨u₁, u₂ ++ [y] ++ v₂, v₃, by simp [w, List.append_assoc]⟩

/-- The finite partially ordered set $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$
of rare letters of $\mathbf{p}$. Defined as a semireducible wrapper around
`{x : α // x ∈ rareLetters p}` so its `PartialOrder` instance (`instPartialOrderRarePoset`) does
not collide with `Subtype.instLE` when `α` carries an `LE` instance (such as `Fin n`). -/
def RarePoset [DecidableEq α] (p : addIdempSemiring.Term α) : Type u :=
  {x : α // x ∈ rareLetters p}

/-- `Fintype` instance on `RarePoset p`. -/
noncomputable instance instFintypeRarePoset [DecidableEq α] (p : addIdempSemiring.Term α) :
    Fintype (RarePoset p) :=
  inferInstanceAs (Fintype {x : α // x ∈ rareLetters p})

/-- `DecidableEq` instance on `RarePoset p`. -/
instance instDecidableEqRarePoset [DecidableEq α] (p : addIdempSemiring.Term α) :
    DecidableEq (RarePoset p) :=
  inferInstanceAs (DecidableEq {x : α // x ∈ rareLetters p})

/-- `PartialOrder` on `RarePoset p` via `Precedes p`. -/
noncomputable instance instPartialOrderRarePoset [DecidableEq α] (p : addIdempSemiring.Term α) :
    PartialOrder (RarePoset p) where
  le a b := Precedes p a.1 b.1
  le_refl a := precedes_refl p a.1
  le_trans _ _ _ := precedes_trans
  le_antisymm a b hab hba :=
    Subtype.ext (precedes_antisymm_of_isRare (mem_rareLetters.mp a.2) hab hba)

private lemma sigmaEq_wrapList_congr (l r : List α) {w₁ w₂ : FreeSemigroup α}
    (hw12 : SigmaEq w₁.toTerm w₂.toTerm) :
    SigmaEq (FreeSemigroup.wrapList l w₁ r).toTerm (FreeSemigroup.wrapList l w₂ r).toTerm := by
  have hp : SigmaEq (FreeSemigroup.prependList l w₁).toTerm
      (FreeSemigroup.prependList l w₂).toTerm := by
    cases l with
    | nil => exact hw12
    | cons b t' =>
      exact sigmaEq_trans (sigmaEq_toTerm_mul ⟨b, t'⟩ w₁)
        (sigmaEq_trans (sigmaEq_mul (sigmaEq_refl _) hw12)
          (sigmaEq_toTerm_mul ⟨b, t'⟩ w₂).symm)
  cases r with
  | nil =>
    have h1 : FreeSemigroup.wrapList l w₁ [] = FreeSemigroup.prependList l w₁ :=
      FreeSemigroup.toList_injective (by simp)
    have h2 : FreeSemigroup.wrapList l w₂ [] = FreeSemigroup.prependList l w₂ :=
      FreeSemigroup.toList_injective (by simp)
    rw [h1, h2]
    exact hp
  | cons b t' =>
    exact sigmaEq_trans (sigmaEq_toTerm_mul _ ⟨b, t'⟩)
      (sigmaEq_trans (sigmaEq_mul hp (sigmaEq_refl _))
        (sigmaEq_toTerm_mul _ ⟨b, t'⟩).symm)

/-- **Lemma 3** (`\label{squaring lemma}`): If $\mathbf{w}_1 \mathbf{w}_2 \mathbf{w}_3
\ge_{\Sigma} \mathbf{p}$ and $\mathbf{w}_2$ contains no rare letters of $\mathbf{p}$, then
$\mathbf{p} \le_{\Sigma} \mathbf{w}_1 \mathbf{w}_2^{(2)} \mathbf{w}_3$. -/
theorem squaring_lemma [DecidableEq α] {p : addIdempSemiring.Term α}
    (l₁ l₂ l₃ : List α) (hne : l₁ ++ l₂ ++ l₃ ≠ []) (hne' : l₁ ++ sqList l₂ ++ l₃ ≠ [])
    (hw : SigmaLe p (FreeSemigroup.ofList (l₁ ++ l₂ ++ l₃) hne).toTerm)
    (hnorare : ∀ x ∈ l₂, ¬ IsRare p x) :
    SigmaLe p (FreeSemigroup.ofList (l₁ ++ sqList l₂ ++ l₃) hne').toTerm := by
  induction l₂ generalizing l₁ with
  | nil =>
    have heq : FreeSemigroup.ofList (l₁ ++ sqList [] ++ l₃) hne' =
        FreeSemigroup.ofList (l₁ ++ [] ++ l₃) hne := FreeSemigroup.toList_injective rfl
    rwa [heq]
  | cons x t ih =>
    have hx_not_rare : ¬ IsRare p x := hnorare x List.mem_cons_self
    have hx_in_p : x ∈ p.varFinset := by
      refine vars_subset_of_sigmaLe hw ?_
      rw [FreeSemigroup.mem_vars, FreeSemigroup.toList_ofList]
      simp
    have hex : ∃ u : FreeSemigroup α, SigmaLe p u.toTerm ∧ OccursBefore u x x := by
      by_contra hno
      exact hx_not_rare ⟨hx_in_p, fun u hu hocc ↦ hno ⟨u, hu, hocc⟩⟩
    rcases hex with ⟨u, hu, u₁, u₂, u₃, hu_eq⟩
    have hex_m : ∃ m : List α,
        SigmaLe p (FreeSemigroup.wrapList u₁ (FreeSemigroup.of x) (x :: (m ++ u₃))).toTerm := by
      cases u₂ with
      | nil =>
        have hu_w : u = FreeSemigroup.wrapList u₁ (FreeSemigroup.of x) (x :: ([] ++ u₃)) :=
          FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hu_eq)
        exact ⟨[], hu_w ▸ hu⟩
      | cons a s =>
        let z : FreeSemigroup α := ⟨a, s⟩
        let lhs_w := FreeSemigroup.wrapList u₁ (FreeSemigroup.of x * z * FreeSemigroup.of x) u₃
        let rhs_w := FreeSemigroup.wrapList u₁ (FreeSemigroup.of x) (x :: ((z * z).toList ++ u₃))
        have hu_l : u = lhs_w := FreeSemigroup.toList_injective
          (by rw [hu_eq]; simp [lhs_w, z, List.append_assoc]; rfl)
        have hinner : SigmaEq (FreeSemigroup.of x * z * FreeSemigroup.of x).toTerm
            (FreeSemigroup.of x * FreeSemigroup.of x * (z * z)).toTerm := by
          have ha : SigmaEq (FreeSemigroup.of x * z * FreeSemigroup.of x).toTerm
              (mulTerm (mulTerm (.var x) z.toTerm) (.var x)) :=
            sigmaEq_trans (sigmaEq_toTerm_mul _ _)
              (sigmaEq_mul (sigmaEq_toTerm_mul _ _) (sigmaEq_refl _))
          have hb : SigmaEq (mulTerm (mulTerm (.var x) z.toTerm) (.var x))
              (mulTerm (powSuccTerm z.toTerm 1) (powSuccTerm (.var x) 1)) :=
            (sigmaEq_semigroup₂ (.var x) z.toTerm).symm
          have hc : SigmaEq (mulTerm (powSuccTerm z.toTerm 1) (powSuccTerm (.var x) 1))
              (mulTerm (powSuccTerm (.var x) 1) (powSuccTerm z.toTerm 1)) :=
            sigmaEq_semigroup₁ z.toTerm (.var x)
          have hd : SigmaEq (mulTerm (powSuccTerm (.var x) 1) (powSuccTerm z.toTerm 1))
              (FreeSemigroup.of x * FreeSemigroup.of x * (z * z)).toTerm := by
            have hx2 : SigmaEq (powSuccTerm (.var x) 1)
                (FreeSemigroup.of x * FreeSemigroup.of x).toTerm :=
              (sigmaEq_toTerm_mul (FreeSemigroup.of x) (FreeSemigroup.of x)).symm
            have hz2 : SigmaEq (powSuccTerm z.toTerm 1) (z * z).toTerm :=
              (sigmaEq_toTerm_mul z z).symm
            exact sigmaEq_trans (sigmaEq_mul hx2 hz2) (sigmaEq_toTerm_mul _ _).symm
          exact sigmaEq_trans ha (sigmaEq_trans hb (sigmaEq_trans hc hd))
        have hrhs :
            FreeSemigroup.wrapList u₁ (FreeSemigroup.of x * FreeSemigroup.of x * (z * z)) u₃ =
              rhs_w := FreeSemigroup.toList_injective (by simp [rhs_w, List.append_assoc])
        have hfull : SigmaEq lhs_w.toTerm rhs_w.toTerm :=
          hrhs ▸ sigmaEq_wrapList_congr u₁ u₃ hinner
        exact ⟨(z * z).toList, sigmaLe_congr (sigmaEq_refl p) hfull (hu_l ▸ hu)⟩
    rcases hex_m with ⟨m, hm⟩
    let r_w := t ++ l₃
    let r_u := x :: (m ++ u₃)
    have hw_wrap : FreeSemigroup.ofList (l₁ ++ (x :: t) ++ l₃) hne =
        FreeSemigroup.wrapList l₁ (FreeSemigroup.of x) r_w :=
      FreeSemigroup.toList_injective (by simp [r_w, List.append_assoc])
    have hstep1 := sigmaLe_crossing_list l₁ (FreeSemigroup.of x) r_w u₁ r_u
    have hmid : SigmaLe p (FreeSemigroup.wrapList l₁ (FreeSemigroup.of x) r_u).toTerm :=
      sigmaLe_trans (sigmaLe_add_of_sigmaLe (hw_wrap ▸ hw) hm) hstep1
    have hmid_eq : FreeSemigroup.wrapList l₁ (FreeSemigroup.of x) r_u =
        FreeSemigroup.wrapList (l₁ ++ [x]) (FreeSemigroup.of x) (m ++ u₃) :=
      FreeSemigroup.toList_injective (by simp [r_u, List.append_assoc])
    have hstep2 := sigmaLe_crossing_list (l₁ ++ [x]) (FreeSemigroup.of x) (m ++ u₃) l₁ r_w
    have hnext : SigmaLe p (FreeSemigroup.wrapList (l₁ ++ [x]) (FreeSemigroup.of x) r_w).toTerm :=
      sigmaLe_trans (sigmaLe_add_of_sigmaLe (hmid_eq ▸ hmid) (hw_wrap ▸ hw)) hstep2
    have hnext_eq : FreeSemigroup.wrapList (l₁ ++ [x]) (FreeSemigroup.of x) r_w =
        FreeSemigroup.ofList ((l₁ ++ [x, x]) ++ t ++ l₃) (by simp) :=
      FreeSemigroup.toList_injective (by simp [r_w, List.append_assoc])
    have hfinal := ih (l₁ ++ [x, x]) (by simp) (by simp) (hnext_eq ▸ hnext)
      (fun y hy ↦ hnorare y (List.mem_cons_of_mem x hy))
    have hlist_eq : FreeSemigroup.ofList ((l₁ ++ [x, x]) ++ sqList t ++ l₃) (by simp) =
        FreeSemigroup.ofList (l₁ ++ sqList (x :: t) ++ l₃) hne' :=
      FreeSemigroup.toList_injective (by simp [List.append_assoc])
    rwa [hlist_eq] at hfinal

/-! ### Lemma 4 (`\label{max chain}`) -/

private lemma exists_first_pred {α : Type*} (P : α → Prop) :
    ∀ l : List α, (∃ x ∈ l, P x) → ∃ l₁ y l₂, l = l₁ ++ [y] ++ l₂ ∧ P y ∧ ∀ z ∈ l₁, ¬ P z
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: t, hex => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have hex' : ∃ x ∈ t, P x := by
        rcases hex with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact (ha hpx).elim
        · exact ⟨x, hxt, hpx⟩
      rcases exists_first_pred P t hex' with ⟨l₁, y, l₂, rfl, hpy, hno⟩
      refine ⟨a :: l₁, y, l₂, rfl, hpy, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzl
      · exact ha
      · exact hno z hzl

private lemma exists_last_pred {α : Type*} (P : α → Prop)
    (l : List α) (hex : ∃ x ∈ l, P x) :
    ∃ l₁ y l₂, l = l₁ ++ [y] ++ l₂ ∧ P y ∧ ∀ z ∈ l₂, ¬ P z := by
  have hex_rev : ∃ x ∈ l.reverse, P x := by
    rcases hex with ⟨x, hx, hpx⟩; exact ⟨x, List.mem_reverse.mpr hx, hpx⟩
  rcases exists_first_pred P l.reverse hex_rev with ⟨r₁, y, r₂, hr_eq, hpy, hno⟩
  refine ⟨r₂.reverse, y, r₁.reverse, ?_, hpy, fun z hz ↦ hno z (List.mem_reverse.mp hz)⟩
  have hrev := congrArg List.reverse hr_eq
  simpa [List.append_assoc] using hrev

private lemma sqList_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) : sqList l ≠ [] := by
  cases l <;> simp_all

/-- **Lemma 4** (`\label{max chain}`): For any non-degenerate polynomial $\mathbf{p}$ and any
word $\mathbf{w} \ge_{\Sigma} \mathbf{p}$, the set $R(\mathbf{p}) \cap c(\mathbf{w})$ is a
maximal chain in $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$. -/
theorem rareLetters_inter_vars_isMaxChain [DecidableEq α] {p : addIdempSemiring.Term α}
    (hnd : ¬ IsDegenerate p) {w : FreeSemigroup α} (hw : SigmaLe p w.toTerm) :
    IsMaxChain (fun a b : RarePoset p ↦ a ≤ b) {a : RarePoset p | a.1 ∈ w.vars} := by
  classical
  let C : Set (RarePoset p) := {a : RarePoset p | a.1 ∈ w.vars}
  have hw_ne : w.toList ≠ [] := w.toList_ne_nil
  have hw_sq_ne : sqList w.toList ≠ [] := sqList_ne_nil hw_ne
  have hC_nonempty : C.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hnorare : ∀ x ∈ w.toList, ¬ IsRare p x := by
      intro x hx hxr
      have hxC : (⟨x, mem_rareLetters.mpr hxr⟩ : RarePoset p) ∈ C :=
        FreeSemigroup.mem_vars.mpr hx
      rw [hemp] at hxC
      exact hxC
    have hw_self : FreeSemigroup.ofList ([] ++ w.toList ++ []) (by simp [hw_ne]) = w :=
      FreeSemigroup.toList_injective (by simp)
    have hwsq_raw := squaring_lemma [] w.toList [] (by simp [hw_ne]) (by simp [hw_sq_ne])
      (hw_self ▸ hw) hnorare
    have hwsq : SigmaLe p (wordSq w).toTerm := by
      have heq : FreeSemigroup.ofList ([] ++ sqList w.toList ++ []) (by simp [hw_sq_ne]) =
          wordSq w := FreeSemigroup.toList_injective (by simp)
      rwa [heq] at hwsq_raw
    have hdeg : IsDegenerate p := by
      rw [IsDegenerate, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have ha_var : a ∈ p.varFinset := (mem_rareLetters.mp ha).1
      rw [Term.varFinset_eq_biUnion_vars, Finset.mem_biUnion] at ha_var
      rcases ha_var with ⟨v, hv, hav⟩
      have h1 : SigmaLe p (addTerm v.toTerm (wordSq w).toTerm) :=
        sigmaLe_add_of_sigmaLe (sigmaLe_of_mem_wordSupport hv) hwsq
      have h2 : SigmaEq (addTerm v.toTerm (wordSq w).toTerm)
          (mulTerm (powSuccTerm v.toTerm 1) (powSuccTerm (wordSq w).toTerm 1)) :=
        sigmaEq_trans (sigmaEq_add (sigmaEq_refl v.toTerm) (sigmaEq_wordSq_self_sq w))
          (sigmaEq_squareSummand v.toTerm (wordSq w).toTerm)
      let big := (v * v) * (wordSq w * wordSq w)
      have h3 : SigmaEq (mulTerm (powSuccTerm v.toTerm 1) (powSuccTerm (wordSq w).toTerm 1))
          big.toTerm := by
        have hv2 : SigmaEq (powSuccTerm v.toTerm 1) (v * v).toTerm :=
          (sigmaEq_toTerm_mul v v).symm
        have hw2 : SigmaEq (powSuccTerm (wordSq w).toTerm 1) (wordSq w * wordSq w).toTerm :=
          (sigmaEq_toTerm_mul (wordSq w) (wordSq w)).symm
        exact sigmaEq_trans (sigmaEq_mul hv2 hw2) (sigmaEq_toTerm_mul _ _).symm
      have hbig : SigmaLe p big.toTerm :=
        sigmaLe_congr (sigmaEq_refl p) (sigmaEq_trans h2 h3) h1
      rcases List.append_of_mem (FreeSemigroup.mem_vars.mp hav) with ⟨l₁, l₂, hv_eq⟩
      have hocc : OccursBefore big a a :=
        ⟨l₁, l₂ ++ l₁, l₂ ++ (wordSq w * wordSq w).toList, by
          simp [big, hv_eq, List.append_assoc]⟩
      exact (mem_rareLetters.mp ha).2 big hbig hocc
    exact hnd hdeg
  have hC_chain : IsChain (fun a b : RarePoset p ↦ a ≤ b) C := by
    intro a ha b hb hab
    have ha_mem : a.1 ∈ w.toList := FreeSemigroup.mem_vars.mp ha
    have hb_mem : b.1 ∈ w.toList := FreeSemigroup.mem_vars.mp hb
    rcases List.append_of_mem ha_mem with ⟨l₁, l₂, hw_eq⟩
    rw [hw_eq, List.mem_append, List.mem_cons] at hb_mem
    rcases hb_mem with hb1 | (hb_eq | hb2)
    · rcases List.append_of_mem hb1 with ⟨s₁, s₂, hl1⟩
      right; exact Or.inr ⟨w, hw, s₁, s₂, l₂, by simp [hw_eq, hl1, List.append_assoc]⟩
    · exact (hab (Subtype.ext hb_eq.symm)).elim
    · rcases List.append_of_mem hb2 with ⟨s₁, s₂, hl2⟩
      left; exact Or.inr ⟨w, hw, l₁, s₁, s₂, by simp [hw_eq, hl2, List.append_assoc]⟩
  refine ⟨hC_chain, fun t ht hCt ↦ Set.Subset.antisymm hCt fun x hxt ↦ ?_⟩
  by_contra hxC
  have hx_not_w : x.1 ∉ w.toList := fun h ↦ hxC (FreeSemigroup.mem_vars.mpr h)
  by_cases hall_ge : ∀ c ∈ C, x ≤ c
  · -- Case 1: x is below every element of C
    rcases hC_nonempty with ⟨c₀, hc₀⟩
    rcases exists_first_pred (fun z ↦ z ∈ rareLetters p) w.toList
      ⟨c₀.1, FreeSemigroup.mem_vars.mp hc₀, c₀.2⟩ with ⟨w₁, y, w₂, hw_eq, hy_rare, hw₁_no⟩
    let yc : RarePoset p := ⟨y, hy_rare⟩
    have hyc_mem : yc ∈ C := FreeSemigroup.mem_vars.mpr (by dsimp [yc]; simp [hw_eq])
    have hxy_le : x ≤ yc := hall_ge yc hyc_mem
    have hxy_ne : x.1 ≠ y := fun h ↦ hx_not_w (by simp [hw_eq, h])
    rcases hxy_le with heq | ⟨u, hu, u₁, u₂, u₃, hu_eq⟩
    · exact hxy_ne heq
    · have hw1_sq := squaring_lemma [] w₁ (y :: w₂) (by simp) (by simp)
        (by have heq : FreeSemigroup.ofList ([] ++ w₁ ++ (y :: w₂)) (by simp) = w :=
              FreeSemigroup.toList_injective (by simp [hw_eq])
            rw [heq]; exact hw)
        (fun z hz hrr ↦ hw₁_no z hz (mem_rareLetters.mpr hrr))
      have hw_wrap : FreeSemigroup.ofList ([] ++ sqList w₁ ++ (y :: w₂)) (by simp) =
          FreeSemigroup.wrapList (sqList w₁) (FreeSemigroup.of y) w₂ :=
        FreeSemigroup.toList_injective (by simp [List.append_assoc])
      have hu_wrap : u = FreeSemigroup.wrapList (u₁ ++ [x.1] ++ u₂) (FreeSemigroup.of y) u₃ :=
        FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hu_eq)
      have hcross1 := sigmaLe_crossing_list (u₁ ++ [x.1] ++ u₂) (FreeSemigroup.of y) u₃
        (sqList w₁) w₂
      have hm1 : SigmaLe p
          (FreeSemigroup.wrapList (u₁ ++ [x.1] ++ u₂) (FreeSemigroup.of y) w₂).toTerm :=
        sigmaLe_trans (sigmaLe_add_of_sigmaLe (hu_wrap ▸ hu) (hw_wrap ▸ hw1_sq)) hcross1
      have hdel_sq := sigmaLe_sqList_prefix w₁ (y :: w₂) (List.cons_ne_nil y w₂)
      have hdel_eq1 : FreeSemigroup.ofList ([] ++ sqList w₁ ++ (y :: w₂)) (by simp) =
          FreeSemigroup.wrapList (sqList w₁) (FreeSemigroup.of y) w₂ :=
        FreeSemigroup.toList_injective (by simp [List.append_assoc])
      have hdel_eq2 : FreeSemigroup.ofList (y :: w₂) (List.cons_ne_nil y w₂) =
          FreeSemigroup.wrapList [] (FreeSemigroup.of y) w₂ :=
        FreeSemigroup.toList_injective rfl
      have hyw2 : SigmaLe p (FreeSemigroup.wrapList [] (FreeSemigroup.of y) w₂).toTerm :=
        sigmaLe_trans (hw_wrap ▸ hw1_sq) (hdel_eq1 ▸ hdel_eq2 ▸ hdel_sq)
      let pref : FreeSemigroup α := FreeSemigroup.ofList (u₁ ++ [x.1] ++ u₂) (by simp)
      let suf : FreeSemigroup α := FreeSemigroup.wrapList [] (FreeSemigroup.of y) w₂
      have hps_eq : pref * suf =
          FreeSemigroup.wrapList (u₁ ++ [x.1] ++ u₂) (FreeSemigroup.of y) w₂ :=
        FreeSemigroup.toList_injective (by simp [pref, suf, List.append_assoc])
      have hsq_r := sigmaEq_squaringRight suf.toTerm pref.toTerm
      have hlhs : SigmaEq (addTerm (pref * suf).toTerm suf.toTerm)
          (addTerm (mulTerm pref.toTerm suf.toTerm) suf.toTerm) :=
        sigmaEq_add (sigmaEq_toTerm_mul pref suf) (sigmaEq_refl _)
      have hrhs : SigmaEq (mulTerm (powSuccTerm pref.toTerm 1) suf.toTerm)
          ((pref * pref) * suf).toTerm :=
        sigmaEq_trans (sigmaEq_mul (sigmaEq_toTerm_mul pref pref).symm (sigmaEq_refl _))
          (sigmaEq_toTerm_mul (pref * pref) suf).symm
      have hbig : SigmaLe p ((pref * pref) * suf).toTerm :=
        sigmaLe_congr (sigmaEq_refl p) (sigmaEq_trans hlhs (sigmaEq_trans hsq_r hrhs))
          (sigmaLe_add_of_sigmaLe (hps_eq ▸ hm1) hyw2)
      exact (mem_rareLetters.mp x.2).2 ((pref * pref) * suf) hbig
        ⟨u₁, u₂ ++ u₁, u₂ ++ [y] ++ w₂, by simp [pref, suf, List.append_assoc]⟩
  · by_cases hall_le : ∀ c ∈ C, c ≤ x
    · -- Case 2: x is above every element of C (dual to Case 1)
      rcases hC_nonempty with ⟨c₀, hc₀⟩
      rcases exists_last_pred (fun z ↦ z ∈ rareLetters p) w.toList
        ⟨c₀.1, FreeSemigroup.mem_vars.mp hc₀, c₀.2⟩ with ⟨w₁, y, w₂, hw_eq, hy_rare, hw₂_no⟩
      let yc : RarePoset p := ⟨y, hy_rare⟩
      have hyc_mem : yc ∈ C := FreeSemigroup.mem_vars.mpr (by dsimp [yc]; simp [hw_eq])
      have hyx_le : yc ≤ x := hall_le yc hyc_mem
      have hyx_ne : y ≠ x.1 := fun h ↦ hx_not_w (by simp [hw_eq, h])
      rcases hyx_le with heq | ⟨u, hu, u₁, u₂, u₃, hu_eq⟩
      · exact hyx_ne heq
      · have hw2_sq := squaring_lemma (w₁ ++ [y]) w₂ [] (by simp) (by simp)
          (by have heq : FreeSemigroup.ofList ((w₁ ++ [y]) ++ w₂ ++ []) (by simp) = w :=
                FreeSemigroup.toList_injective (by simp [hw_eq, List.append_assoc])
              rw [heq]; exact hw)
          (fun z hz hrr ↦ hw₂_no z hz (mem_rareLetters.mpr hrr))
        have hw_wrap : FreeSemigroup.ofList ((w₁ ++ [y]) ++ sqList w₂ ++ []) (by simp) =
            FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) (sqList w₂) :=
          FreeSemigroup.toList_injective (by simp [List.append_assoc])
        have hu_wrap : u = FreeSemigroup.wrapList u₁ (FreeSemigroup.of y) (u₂ ++ [x.1] ++ u₃) :=
          FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hu_eq)
        have hcross1 := sigmaLe_crossing_list w₁ (FreeSemigroup.of y) (sqList w₂) u₁
          (u₂ ++ [x.1] ++ u₃)
        have hm1 : SigmaLe p
            (FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) (u₂ ++ [x.1] ++ u₃)).toTerm :=
          sigmaLe_trans (sigmaLe_add_of_sigmaLe (hw_wrap ▸ hw2_sq) (hu_wrap ▸ hu)) hcross1
        have hdel_sq := sigmaLe_sqList_suffix (w₁ ++ [y]) w₂ (by simp)
        have hdel_eq1 : FreeSemigroup.ofList ((w₁ ++ [y]) ++ sqList w₂) (by simp) =
            FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) (sqList w₂) :=
          FreeSemigroup.toList_injective (by simp [List.append_assoc])
        have hdel_eq2 : FreeSemigroup.ofList (w₁ ++ [y]) (by simp) =
            FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) [] :=
          FreeSemigroup.toList_injective (by simp)
        have hw1y : SigmaLe p (FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) []).toTerm :=
          sigmaLe_trans (hw_wrap ▸ hw2_sq) (hdel_eq1 ▸ hdel_eq2 ▸ hdel_sq)
        let pref : FreeSemigroup α := FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) []
        let suf : FreeSemigroup α := FreeSemigroup.ofList (u₂ ++ [x.1] ++ u₃) (by simp)
        have hps_eq : pref * suf =
            FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) (u₂ ++ [x.1] ++ u₃) :=
          FreeSemigroup.toList_injective (by simp [pref, suf, List.append_assoc])
        have hsq_l := sigmaEq_squaringLeft pref.toTerm suf.toTerm
        have hlhs : SigmaEq (addTerm (pref * suf).toTerm pref.toTerm)
            (addTerm (mulTerm pref.toTerm suf.toTerm) pref.toTerm) :=
          sigmaEq_add (sigmaEq_toTerm_mul pref suf) (sigmaEq_refl _)
        have hrhs : SigmaEq (mulTerm pref.toTerm (powSuccTerm suf.toTerm 1))
            (pref * (suf * suf)).toTerm :=
          sigmaEq_trans (sigmaEq_mul (sigmaEq_refl _) (sigmaEq_toTerm_mul suf suf).symm)
            (sigmaEq_toTerm_mul pref (suf * suf)).symm
        have hbig : SigmaLe p (pref * (suf * suf)).toTerm :=
          sigmaLe_congr (sigmaEq_refl p) (sigmaEq_trans hlhs (sigmaEq_trans hsq_l hrhs))
            (sigmaLe_add_of_sigmaLe (hps_eq ▸ hm1) hw1y)
        exact (mem_rareLetters.mp x.2).2 (pref * (suf * suf)) hbig
          ⟨w₁ ++ [y] ++ u₂, u₃ ++ u₂, u₃, by simp [pref, suf, List.append_assoc]⟩
    · -- Case 3: x lies strictly between consecutive elements y and z of C
      push Not at hall_ge hall_le
      rcases hall_ge with ⟨c₁, hc₁C, hnot_xc₁⟩
      rcases hall_le with ⟨c₂, hc₂C, hnot_c₂x⟩
      have hc₁_le_x : c₁ ≤ x := by
        rcases ht (hCt hc₁C) hxt (fun h ↦ hxC (h ▸ hc₁C)) with h1 | h2
        · exact h1
        · exact (hnot_xc₁ h2).elim
      have hx_le_c₂ : x ≤ c₂ := by
        rcases ht hxt (hCt hc₂C) (fun h ↦ hxC (h.symm ▸ hc₂C)) with h1 | h2
        · exact h1
        · exact (hnot_c₂x h2).elim
      let Pbelow (r : α) : Prop := ∃ hr : r ∈ rareLetters p, Precedes p r x.1
      rcases exists_last_pred Pbelow w.toList
        ⟨c₁.1, FreeSemigroup.mem_vars.mp hc₁C, c₁.2, hc₁_le_x⟩ with
        ⟨w₁, y, r_after, hw_eq, ⟨hy_rare, hy_le_x⟩, hr_after_no⟩
      let yc : RarePoset p := ⟨y, hy_rare⟩
      have hc₂_mem_after : c₂.1 ∈ r_after := by
        have hm := FreeSemigroup.mem_vars.mp hc₂C
        simp only [hw_eq, List.append_assoc, List.mem_append, List.mem_cons] at hm
        rcases hm with hm1 | hm_eq | hm2
        · rcases List.append_of_mem hm1 with ⟨s₁, s₂, hw1⟩
          have hc₂_le_y : c₂ ≤ yc := by
            dsimp [yc]
            exact Or.inr ⟨w, hw, s₁, s₂, r_after, by simp [hw_eq, hw1, List.append_assoc]⟩
          exact (hnot_c₂x (le_trans hc₂_le_y hy_le_x)).elim
        · simp only [List.not_mem_nil, or_false] at hm_eq
          exact (hnot_c₂x ((Subtype.ext hm_eq : c₂ = yc) ▸ hy_le_x)).elim
        · exact hm2
      rcases exists_first_pred (fun r ↦ r ∈ rareLetters p) r_after
        ⟨c₂.1, hc₂_mem_after, c₂.2⟩ with ⟨w₂, z, w₃, hr_eq, hz_rare, hw₂_no⟩
      let zc : RarePoset p := ⟨z, hz_rare⟩
      have hw_full : w.toList = w₁ ++ [y] ++ w₂ ++ [z] ++ w₃ := by
        simp [hw_eq, hr_eq, List.append_assoc]
      have hzc_mem : zc ∈ C := FreeSemigroup.mem_vars.mpr (by dsimp [zc]; simp [hw_full])
      have hx_le_z : x ≤ zc := by
        rcases ht hxt (hCt hzc_mem) (fun h ↦ hxC (h.symm ▸ hzc_mem)) with h1 | h2
        · exact h1
        · exact (hr_after_no z (by simp [hr_eq]) ⟨hz_rare, h2⟩).elim
      have hyx_ne : y ≠ x.1 := fun h ↦ hx_not_w (by simp [hw_full, h])
      have hxz_ne : x.1 ≠ z := fun h ↦ hx_not_w (by simp [hw_full, h])
      rcases hy_le_x with heq1 | ⟨u, hu, u₁, u₂, u₃, hu_eq⟩
      · exact hyx_ne heq1
      · rcases hx_le_z with heq2 | ⟨v, hv, v₁, v₂, v₃, hv_eq⟩
        · exact hxz_ne heq2
        · have hw2_sq := squaring_lemma (w₁ ++ [y]) w₂ ([z] ++ w₃) (by simp) (by simp)
            (by have heq : FreeSemigroup.ofList ((w₁ ++ [y]) ++ w₂ ++ ([z] ++ w₃))
                  (by simp) = w :=
                  FreeSemigroup.toList_injective (by simp [hw_full, List.append_assoc])
                rw [heq]; exact hw)
            (fun r hr hrr ↦ hw₂_no r hr (mem_rareLetters.mpr hrr))
          have hu_wrap : u = FreeSemigroup.wrapList (u₁ ++ [y] ++ u₂) (FreeSemigroup.of x.1) u₃ :=
            FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hu_eq)
          have hv_wrap : v = FreeSemigroup.wrapList v₁ (FreeSemigroup.of x.1) (v₂ ++ [z] ++ v₃) :=
            FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hv_eq)
          have huv_cross := sigmaLe_crossing_list (u₁ ++ [y] ++ u₂) (FreeSemigroup.of x.1) u₃
            v₁ (v₂ ++ [z] ++ v₃)
          have huv : SigmaLe p
              (FreeSemigroup.wrapList (u₁ ++ [y] ++ u₂) (FreeSemigroup.of x.1)
                (v₂ ++ [z] ++ v₃)).toTerm :=
            sigmaLe_trans (sigmaLe_add_of_sigmaLe (hu_wrap ▸ hu) (hv_wrap ▸ hv)) huv_cross
          have hdel := sigmaLe_sqList_infix (w₁ ++ [y]) w₂ ([z] ++ w₃) (by simp) (by simp)
          have hwyz : SigmaLe p
              (FreeSemigroup.ofList ((w₁ ++ [y]) ++ ([z] ++ w₃)) (by simp)).toTerm :=
            sigmaLe_trans hw2_sq hdel
          have hwyz_wrap1 : FreeSemigroup.ofList ((w₁ ++ [y]) ++ ([z] ++ w₃)) (by simp) =
              FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) ([z] ++ w₃) :=
            FreeSemigroup.toList_injective (by simp [List.append_assoc])
          have huv_wrap_y : FreeSemigroup.wrapList (u₁ ++ [y] ++ u₂) (FreeSemigroup.of x.1)
              (v₂ ++ [z] ++ v₃) =
              FreeSemigroup.wrapList u₁ (FreeSemigroup.of y) (u₂ ++ [x.1] ++ v₂ ++ [z] ++ v₃) :=
            FreeSemigroup.toList_injective (by simp [List.append_assoc])
          have hcross_y := sigmaLe_crossing_list w₁ (FreeSemigroup.of y) ([z] ++ w₃)
            u₁ (u₂ ++ [x.1] ++ v₂ ++ [z] ++ v₃)
          have hm_y : SigmaLe p
              (FreeSemigroup.wrapList w₁ (FreeSemigroup.of y)
                (u₂ ++ [x.1] ++ v₂ ++ [z] ++ v₃)).toTerm :=
            sigmaLe_trans (sigmaLe_add_of_sigmaLe (hwyz_wrap1 ▸ hwyz) (huv_wrap_y ▸ huv)) hcross_y
          have hm_y_wrap_z : FreeSemigroup.wrapList w₁ (FreeSemigroup.of y)
              (u₂ ++ [x.1] ++ v₂ ++ [z] ++ v₃) =
              FreeSemigroup.wrapList (w₁ ++ [y] ++ u₂ ++ [x.1] ++ v₂) (FreeSemigroup.of z) v₃ :=
            FreeSemigroup.toList_injective (by simp [List.append_assoc])
          have hwyz_wrap_z : FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) ([z] ++ w₃) =
              FreeSemigroup.wrapList (w₁ ++ [y]) (FreeSemigroup.of z) w₃ :=
            FreeSemigroup.toList_injective (by simp [List.append_assoc])
          have hcross_z := sigmaLe_crossing_list (w₁ ++ [y] ++ u₂ ++ [x.1] ++ v₂)
            (FreeSemigroup.of z) v₃ (w₁ ++ [y]) w₃
          have hm_z : SigmaLe p
              (FreeSemigroup.wrapList (w₁ ++ [y] ++ u₂ ++ [x.1] ++ v₂)
                (FreeSemigroup.of z) w₃).toTerm :=
            sigmaLe_trans (sigmaLe_add_of_sigmaLe (hm_y_wrap_z ▸ hm_y)
              (hwyz_wrap_z ▸ (hwyz_wrap1 ▸ hwyz))) hcross_z
          let A_w : FreeSemigroup α := FreeSemigroup.ofList (w₁ ++ [y]) (by simp)
          let M_w : FreeSemigroup α := FreeSemigroup.ofList (u₂ ++ [x.1] ++ v₂) (by simp)
          let B_w : FreeSemigroup α := FreeSemigroup.ofList ([z] ++ w₃) (by simp)
          have hAB : A_w * B_w = FreeSemigroup.wrapList w₁ (FreeSemigroup.of y) ([z] ++ w₃) :=
            FreeSemigroup.toList_injective (by simp [A_w, B_w, List.append_assoc])
          have hAMB : A_w * (M_w * B_w) =
              FreeSemigroup.wrapList (w₁ ++ [y] ++ u₂ ++ [x.1] ++ v₂) (FreeSemigroup.of z) w₃ :=
            FreeSemigroup.toList_injective (by simp [A_w, M_w, B_w, List.append_assoc])
          have hsum3 : SigmaLe p (addTerm (A_w * B_w).toTerm (A_w * (M_w * B_w)).toTerm) :=
            sigmaLe_add_of_sigmaLe (hAB ▸ (hwyz_wrap1 ▸ hwyz)) (hAMB ▸ hm_z)
          have hd1 : SigmaEq (addTerm (A_w * B_w).toTerm (A_w * (M_w * B_w)).toTerm)
              (mulTerm A_w.toTerm (addTerm B_w.toTerm (mulTerm M_w.toTerm B_w.toTerm))) := by
            refine sigmaEq_trans (sigmaEq_add (sigmaEq_toTerm_mul A_w B_w)
              (sigmaEq_trans (sigmaEq_toTerm_mul A_w (M_w * B_w))
                (sigmaEq_mul (sigmaEq_refl _) (sigmaEq_toTerm_mul M_w B_w)))) ?_
            exact (sigmaEq_left_distrib A_w.toTerm B_w.toTerm (mulTerm M_w.toTerm B_w.toTerm)).symm
          have hcomm_in : SigmaEq (addTerm B_w.toTerm (mulTerm M_w.toTerm B_w.toTerm))
              (addTerm (mulTerm M_w.toTerm B_w.toTerm) B_w.toTerm) :=
            sigmaEq_of_wordSupport_eq (by
              rw [Term.wordSupport_addTerm, Term.wordSupport_addTerm, Finset.union_comm])
          have hd2 :
              SigmaEq (mulTerm A_w.toTerm (addTerm B_w.toTerm (mulTerm M_w.toTerm B_w.toTerm)))
                (A_w * ((M_w * M_w) * B_w)).toTerm := by
            have hstep := sigmaEq_trans hcomm_in (sigmaEq_squaringRight B_w.toTerm M_w.toTerm)
            have hrhs : SigmaEq (mulTerm (powSuccTerm M_w.toTerm 1) B_w.toTerm)
                ((M_w * M_w) * B_w).toTerm :=
              sigmaEq_trans (sigmaEq_mul (sigmaEq_toTerm_mul M_w M_w).symm (sigmaEq_refl _))
                (sigmaEq_toTerm_mul (M_w * M_w) B_w).symm
            exact sigmaEq_trans (sigmaEq_mul (sigmaEq_refl _) (sigmaEq_trans hstep hrhs))
              (sigmaEq_toTerm_mul A_w ((M_w * M_w) * B_w)).symm
          have hbig : SigmaLe p (A_w * ((M_w * M_w) * B_w)).toTerm :=
            sigmaLe_congr (sigmaEq_refl p) (sigmaEq_trans hd1 hd2) hsum3
          exact (mem_rareLetters.mp x.2).2 (A_w * ((M_w * M_w) * B_w)) hbig
            ⟨w₁ ++ [y] ++ u₂, v₂ ++ u₂, v₂ ++ [z] ++ w₃,
              by simp [A_w, M_w, B_w, List.append_assoc]⟩

/-- **Corollary of Lemma 4 (Chain Rare-Letter Poset)**: When $(R(\mathbf{p}),
\xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ is a chain, every rare letter of $\mathbf{p}$ occurs
in every word $\mathbf{w} \ge_{\Sigma} \mathbf{p}$. -/
theorem rareLetters_subset_vars_of_isChain [DecidableEq α] {p : addIdempSemiring.Term α}
    (hchain : IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ)
    {w : FreeSemigroup α} (hw : SigmaLe p w.toTerm) :
    rareLetters p ⊆ w.vars := by
  intro r hr
  by_cases hdeg : IsDegenerate p
  · have hr' := hr
    rw [hdeg] at hr'
    exact (Finset.notMem_empty r hr').elim
  · have hmax := rareLetters_inter_vars_isMaxChain hdeg hw
    have huniv : {a : RarePoset p | a.1 ∈ w.vars} = Set.univ :=
      hmax.2 hchain (Set.subset_univ _)
    have hmem : (⟨r, hr⟩ : RarePoset p) ∈
        ({a : RarePoset p | a.1 ∈ w.vars} : Set (RarePoset p)) := by
      rw [huniv]
      exact Set.mem_univ _
    exact hmem

end RareOrder

end Papers.arxiv_2305_17466
