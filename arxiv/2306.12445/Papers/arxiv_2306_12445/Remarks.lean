module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Lichman, Michał Pawlikowski, Szymon
   Smolarek, Jarosław Swaczyna, "Free group of Hamel functions", arXiv:2306.12445,
   https://arxiv.org/abs/2306.12445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12445.Preliminaries

/-!
# Section 4: Remarks and Two-Fold Compositions of Hamel Functions

This module formalizes Section 4 (*Remarks*, `main.tex:289-306`) of Lichman, Pawlikowski,
Smolarek, and Swaczyna, *"Free group of Hamel functions"* (`arXiv:2306.12445`), proving both
cited Matusik–Natkaniec lemmas directly from first principles under standard Lean axioms:

* `exists_hamelFunction_extending_linearIndependent` (Matusik–Natkaniec Lemma 2.1, cited at
  `main.tex:296, 304`): Every function $h_0 : A \to \mathbb{R}$ defined on a $\mathbb{Q}$-linearly
  independent subset $A \subseteq \mathbb{R}$ extends to a Hamel function $h : \mathbb{R} \to
  \mathbb{R}$.
* `hamelFunction_of_const_on_basis_bijective_compl` and
  `exists_hamelFunction_linearIndependent_range` (Matusik–Natkaniec Theorem 2.3 and its proof,
  cited at `main.tex:296, 303`): Given Hamel bases $H, H'$ of $\mathbb{R}$ over $\mathbb{Q}$, any
  $f : \mathbb{R} \to \mathbb{R}$ mapping $\mathbb{R} \setminus H$ bijectively onto $H'$ and
  satisfying $f|_H \equiv f(0)$ is a Hamel function with $\mathrm{rng}(f) = H'$.
* `constant_eq_comp_two_hamelFunctions`: **Corollary 1** (`\label{stale}`, `main.tex:292-294`),
  showing every constant function $g : \mathbb{R} \to \mathbb{R}$ is a composition $h \circ f$ of
  two Hamel functions.
* `eq_comp_two_hamelFunctions_of_const_on_hamelBasis_insert_zero`: **Corollary 2**
  (`main.tex:299-301`), showing every $g : \mathbb{R} \to \mathbb{R}$ constant on $H \cup \{0\}$
  for some Hamel basis $H$ of $\mathbb{R}$ over $\mathbb{Q}$ is a composition $h \circ f$ of two
  Hamel functions.
-/

@[expose] public section

noncomputable section

open Cardinal Function Module Set Submodule

namespace Papers.arxiv_2306_12445

/-! ### Hamel Bases of $\mathbb{R}$ over $\mathbb{Q}$ and Cardinality of Their Complements -/

/-- A subset $H \subseteq \mathbb{R}$ is a *Hamel basis of $\mathbb{R}$* (`main.tex:300`) if it is
a basis of $\mathbb{R}$ as a vector space over $\mathbb{Q}$. -/
def IsRealHamelBasis (H : Set ℝ) : Prop :=
  IsQBasis H

/-- Existence of a Hamel basis of $\mathbb{R}$ over $\mathbb{Q}$. -/
theorem exists_isRealHamelBasis : ∃ H : Set ℝ, IsRealHamelBasis H :=
  ⟨range (Basis.ofVectorSpace ℚ ℝ), basis_range_isQBasis (Basis.ofVectorSpace ℚ ℝ)⟩

private theorem ne_zero_of_mem_linearIndepOn {H : Set ℝ} (hli : LinearIndepOn ℚ id H)
    {x : ℝ} (hx : x ∈ H) : x ≠ 0 := by
  have hli' : LinearIndependent ℚ ((↑) : H → ℝ) := hli.linearIndependent
  exact fun h0 => hli'.ne_zero (⟨x, hx⟩ : H) h0

/-- Zero never belongs to a Hamel basis of $\mathbb{R}$ over $\mathbb{Q}$. -/
theorem zero_notMem_of_isRealHamelBasis {H : Set ℝ} (hH : IsRealHamelBasis H) :
    (0 : ℝ) ∉ H := fun h0 =>
  ne_zero_of_mem_linearIndepOn hH.1 h0 rfl

/-- Every Hamel basis of $\mathbb{R}$ over $\mathbb{Q}$ is nonempty. -/
theorem nonempty_of_isRealHamelBasis {H : Set ℝ} (hH : IsRealHamelBasis H) :
    H.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have h1 : (1 : ℝ) ∈ span ℚ H := by
    rw [hH.2]
    trivial
  rw [hemp, span_empty] at h1
  exact one_ne_zero h1

/-- Every Hamel basis $H$ of $\mathbb{R}$ over $\mathbb{Q}$ has cardinality $\mathfrak{c}$. -/
theorem card_of_isRealHamelBasis {H : Set ℝ} (hH : IsRealHamelBasis H) :
    #H = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le H).trans_eq Cardinal.mk_real) ?_
  by_contra hlt
  push Not at hlt
  rcases exists_notMem_span_rat_of_lt_continuum hlt with ⟨x, hx⟩
  rw [hH.2] at hx
  exact hx trivial

/-- If $H$ is $\mathbb{Q}$-linearly independent in $\mathbb{R}$ and $h, b_0 \in H$, then
$h + b_0 \notin H$. -/
private theorem add_notMem_of_linearIndep {H : Set ℝ} (hli : LinearIndepOn ℚ id H)
    {h b₀ : ℝ} (hh : h ∈ H) (hb₀ : b₀ ∈ H) : h + b₀ ∉ H := by
  intro hsum
  have hh_ne : h ≠ 0 := ne_zero_of_mem_linearIndepOn hli hh
  have hb₀_ne : b₀ ≠ 0 := ne_zero_of_mem_linearIndepOn hli hb₀
  let u₁ : H := ⟨h, hh⟩
  let u₂ : H := ⟨b₀, hb₀⟩
  let w : H := ⟨h + b₀, hsum⟩
  have hw₁ : w ≠ u₁ := fun heq => hb₀_ne (by have := congrArg Subtype.val heq; linarith)
  have hw₂ : w ≠ u₂ := fun heq => hh_ne (by have := congrArg Subtype.val heq; linarith)
  let c : H →₀ ℚ := Finsupp.single w 1 + Finsupp.single u₁ (-1) + Finsupp.single u₂ (-1)
  have hcomb : (Finsupp.linearCombination ℚ ((↑) : H → ℝ)) c = 0 := by
    simp only [c, map_add, Finsupp.linearCombination_single, u₁, u₂, w, one_smul, neg_smul]
    ring
  have hc0 : c = 0 := hli.linearIndependent (hcomb.trans (map_zero _).symm)
  have hw_val : c w = 1 := by simp [c, hw₁, hw₂]
  rw [hc0] at hw_val
  exact zero_ne_one hw_val

/-- For every Hamel basis $H$ of $\mathbb{R}$ over $\mathbb{Q}$, its complement
$\mathbb{R} \setminus H$ also has cardinality $\mathfrak{c}$. -/
theorem card_compl_of_isRealHamelBasis {H : Set ℝ} (hH : IsRealHamelBasis H) :
    #(Hᶜ : Set ℝ) = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le Hᶜ).trans_eq Cardinal.mk_real) ?_
  rcases nonempty_of_isRealHamelBasis hH with ⟨b₀, hb₀⟩
  let ψ : H → (Hᶜ : Set ℝ) := fun x =>
    ⟨x.1 + b₀, add_notMem_of_linearIndep hH.1 x.2 hb₀⟩
  have hinj : Injective ψ := by
    intro x₁ x₂ heq
    have hval : x₁.1 + b₀ = x₂.1 + b₀ := congrArg Subtype.val heq
    exact Subtype.ext (by linarith)
  rw [← card_of_isRealHamelBasis hH]
  exact Cardinal.mk_le_of_injective hinj

/-! ### Matusik–Natkaniec Lemma 2.1 and Theorem 2.3 -/

private theorem fst_sum_smul_pair {α : Type*} (s : Finset α) (c : α → ℚ) (u v : α → ℝ) :
    (∑ x ∈ s, c x • (u x, v x)).1 = ∑ x ∈ s, c x • u x :=
  map_sum (LinearMap.fst ℚ ℝ ℝ) (fun x => c x • (u x, v x)) s

private theorem snd_sum_smul_pair {α : Type*} (s : Finset α) (c : α → ℚ) (u v : α → ℝ) :
    (∑ x ∈ s, c x • (u x, v x)).2 = ∑ x ∈ s, c x • v x :=
  map_sum (LinearMap.snd ℚ ℝ ℝ) (fun x => c x • (u x, v x)) s

private theorem sum_rat_smul_const {α : Type*} (s : Finset α)
    (c : α → ℚ) (y : ℝ) :
    ∑ x ∈ s, c x • y = (∑ x ∈ s, c x) • y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_smul]

/-- Vertical $\mathbb{Q}$-linear shear $(u, v) \mapsto (u, v + \Phi(u))$ on $\mathbb{R}^2$. -/
private def shearLinearEquiv (Φ : ℝ →ₗ[ℚ] ℝ) : (ℝ × ℝ) ≃ₗ[ℚ] (ℝ × ℝ) where
  toFun p := (p.1, p.2 + Φ p.1)
  map_add' p q := by
    ext
    · simp
    · simp [map_add]
      ring
  map_smul' r p := by
    ext <;> simp [map_smul]
  invFun p := (p.1, p.2 - Φ p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Auxiliary lemma: if $H'$ is a Hamel basis of $\mathbb{R}$ over $\mathbb{Q}$ and
$\delta : \mathbb{R} \to \mathbb{R}$ vanishes on $H'$ while mapping $\mathbb{R} \setminus H'$
bijectively onto $H'$, then $\delta$ is a Hamel function. -/
private theorem isHamelFunction_of_zero_on_basis_bijOn_compl {H' : Set ℝ}
    (hH' : IsRealHamelBasis H') {δ : ℝ → ℝ}
    (hzero : ∀ x ∈ H', δ x = 0) (hbij : BijOn δ H'ᶜ H') :
    IsHamelFunction δ := by
  have hlif : IsLIF δ := by
    rw [isLIF_iff_linearIndependent, linearIndependent_iff']
    intro s c hsum
    have h1 : ∑ x ∈ s, c x • x = 0 := by
      rw [← fst_sum_smul_pair s c (fun x => x) δ, hsum]
      rfl
    have h2 : ∑ x ∈ s, c x • δ x = 0 := by
      rw [← snd_sum_smul_pair s c (fun x => x) δ, hsum]
      rfl
    classical
    have h_off : ∀ x ∈ s, x ∉ H' → c x = 0 := by
      have hs_split := (Finset.sum_filter_add_sum_filter_not s (· ∈ H')
        (fun x => c x • δ x)).symm
      have h_on_zero : ∑ x ∈ s.filter (· ∈ H'), c x • δ x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [hzero x (Finset.mem_filter.mp hx).2, smul_zero]
      have h_off_sum : ∑ x ∈ s.filter (· ∉ H'), c x • δ x = 0 := by
        rw [hs_split, h_on_zero, zero_add] at h2
        exact h2
      let T_off := s.filter (· ∉ H')
      let f_off : T_off → H' := fun x =>
        ⟨δ x.1, hbij.mapsTo (Finset.mem_filter.mp x.2).2⟩
      have hf_off_inj : Injective f_off := by
        intro a b hab
        exact Subtype.ext <| hbij.injOn
          (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp b.2).2
          (Subtype.ext_iff.mp hab)
      have hli_off : LinearIndependent ℚ (fun x : T_off => δ x.1) :=
        hH'.1.linearIndependent.comp f_off hf_off_inj
      rw [Fintype.linearIndependent_iff] at hli_off
      have hsub_sum : ∑ x : T_off, c x.1 • δ x.1 = 0 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach T_off (fun x => c x • δ x)]
        exact h_off_sum
      intro x hxs hxH'
      exact hli_off (fun y => c y.1) hsub_sum ⟨x, Finset.mem_filter.mpr ⟨hxs, hxH'⟩⟩
    have h_on_sum : ∑ x ∈ s.filter (· ∈ H'), c x • x = 0 := by
      have hs_split := (Finset.sum_filter_add_sum_filter_not s (· ∈ H')
        (fun x => c x • x)).symm
      have h_off_zero : ∑ x ∈ s.filter (· ∉ H'), c x • x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hcx := h_off x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
          simp [hcx]
      rw [hs_split, h_off_zero, add_zero] at h1
      exact h1
    let T_on := s.filter (· ∈ H')
    let f_on : T_on → H' := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    have hf_on_inj : Injective f_on := by
      intro a b hab
      have hv : (f_on a : ℝ) = (f_on b : ℝ) := congrArg Subtype.val hab
      exact Subtype.ext hv
    have hli_on : LinearIndependent ℚ (fun x : T_on => x.1) :=
      hH'.1.linearIndependent.comp f_on hf_on_inj
    rw [Fintype.linearIndependent_iff] at hli_on
    have hsub_on : ∑ x : T_on, c x.1 • x.1 = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach T_on (fun x => c x • x)]
      exact h_on_sum
    intro x hxs
    by_cases hxH' : x ∈ H'
    · exact hli_on (fun y => c y.1) hsub_on ⟨x, Finset.mem_filter.mpr ⟨hxs, hxH'⟩⟩
    · exact h_off x hxs hxH'
  rw [isHamelFunction_iff_vertical_mem_span hlif]
  have h_horiz : ∀ u : ℝ, (u, 0) ∈ span ℚ (fnGraph δ) := by
    have hle : (⊤ : Submodule ℚ ℝ) ≤
        (span ℚ (fnGraph δ)).comap (LinearMap.inl ℚ ℝ ℝ) := by
      rw [← hH'.2, span_le]
      intro b hb
      change (b, 0) ∈ span ℚ (fnGraph δ)
      rw [← hzero b hb]
      exact subset_span (pair_mem_fnGraph δ b)
    intro u
    exact hle trivial
  have h_vert_top : (⊤ : Submodule ℚ ℝ) ≤
      (span ℚ (fnGraph δ)).comap (LinearMap.inr ℚ ℝ ℝ) := by
    rw [← hH'.2, span_le]
    intro y' hy'
    rcases hbij.surjOn hy' with ⟨x, _, rfl⟩
    change (0, δ x) ∈ span ℚ (fnGraph δ)
    have hpair : (x, δ x) ∈ span ℚ (fnGraph δ) := subset_span (pair_mem_fnGraph δ x)
    have hx0 : (x, 0) ∈ span ℚ (fnGraph δ) := h_horiz x
    simpa using Submodule.sub_mem _ hpair hx0
  intro z
  exact h_vert_top trivial

/-- **Matusik–Natkaniec Lemma 2.1** (cited at `main.tex:296, 304`):
Every function $h_0 : A \to \mathbb{R}$ defined on a $\mathbb{Q}$-linearly independent subset
$A \subseteq \mathbb{R}$ can be extended to a Hamel function $h : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_hamelFunction_extending_linearIndependent {A : Set ℝ}
    (hA : LinearIndepOn ℚ id A) (h₀ : A → ℝ) :
    ∃ h : ℝ → ℝ, IsHamelFunction h ∧ ∀ x : A, h x.1 = h₀ x := by
  classical
  let b := Basis.extend hA
  let H' : Set ℝ := range b
  have hH' : IsRealHamelBasis H' := basis_range_isQBasis b
  have hAH' : A ⊆ H' := by
    rw [show H' = range (Basis.extend hA) from rfl, Basis.range_extend]
    exact Basis.subset_extend hA
  let g₀ : H' → ℝ := fun y => if hy : y.1 ∈ A then h₀ ⟨y.1, hy⟩ else 0
  let Φ : ℝ →ₗ[ℚ] ℝ := b.constr ℚ (fun i => g₀ ⟨b i, mem_range_self i⟩)
  have hΦ_on_H' : ∀ y : H', Φ y.1 = g₀ y := by
    rintro ⟨_, ⟨i, rfl⟩⟩
    simp [Φ]
  have hcard : #(H'ᶜ : Set ℝ) = #H' :=
    (card_compl_of_isRealHamelBasis hH').trans (card_of_isRealHamelBasis hH').symm
  let eqv : (H'ᶜ : Set ℝ) ≃ H' := Classical.choice (Cardinal.eq.mp hcard)
  let δ : ℝ → ℝ := fun x => if hx : x ∈ H' then 0 else (eqv ⟨x, hx⟩ : ℝ)
  have hδ_zero : ∀ x ∈ H', δ x = 0 := fun x hx => by simp [δ, hx]
  have hδ_bij : BijOn δ H'ᶜ H' := by
    refine ⟨fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_, fun y hy => ?_⟩
    · have hx' : x ∉ H' := hx
      simp only [δ, hx', ↓reduceDIte]
      exact (eqv ⟨x, hx'⟩).2
    · have hx₁' : x₁ ∉ H' := hx₁
      have hx₂' : x₂ ∉ H' := hx₂
      have heq' : (eqv ⟨x₁, hx₁'⟩ : ℝ) = (eqv ⟨x₂, hx₂'⟩ : ℝ) := by
        simpa [δ, hx₁', hx₂'] using heq
      exact congrArg Subtype.val (eqv.injective (Subtype.ext heq'))
    · refine ⟨(eqv.symm ⟨y, hy⟩).1, (eqv.symm ⟨y, hy⟩).2, ?_⟩
      have hx : (eqv.symm ⟨y, hy⟩).1 ∉ H' := (eqv.symm ⟨y, hy⟩).2
      simp [δ, hx]
  have hδ_hf : IsHamelFunction δ :=
    isHamelFunction_of_zero_on_basis_bijOn_compl hH' hδ_zero hδ_bij
  let h : ℝ → ℝ := fun x => Φ x + δ x
  have himg : shearLinearEquiv Φ '' fnGraph δ = fnGraph h := by
    ext ⟨u, v⟩
    simp only [mem_image, Prod.exists, mem_fnGraph_iff]
    constructor
    · rintro ⟨x, y, rfl, hxy⟩
      change (x, δ x + Φ x) = (u, v) at hxy
      injection hxy with h1 h2
      subst h1
      subst h2
      exact add_comm (Φ x) (δ x)
    · intro hv
      refine ⟨u, δ u, rfl, ?_⟩
      change (u, δ u + Φ u) = (u, v)
      rw [← hv]
      exact Prod.ext rfl (add_comm (δ u) (Φ u))
  refine ⟨h, ?_, ?_⟩
  · rw [isHamelFunction_def, ← himg]
    exact isQBasis_image_linearEquiv (shearLinearEquiv Φ) hδ_hf
  · intro x
    have hxH' : x.1 ∈ H' := hAH' x.2
    calc
      h x.1 = Φ x.1 + δ x.1 := rfl
      _ = g₀ ⟨x.1, hxH'⟩ + 0 := by rw [hΦ_on_H' ⟨x.1, hxH'⟩, hδ_zero x.1 hxH']
      _ = h₀ x := by simp [g₀, x.2]

/-- **Matusik–Natkaniec Theorem 2.3 Construction** (cited at `main.tex:296, 303`):
If $H$ and $H'$ are Hamel bases of $\mathbb{R}$ over $\mathbb{Q}$, $f$ maps
$\mathbb{R} \setminus H$ bijectively onto $H'$, and $f|_H \equiv f(0)$, then $f$ is a Hamel
function and $\mathrm{rng}(f) = H'$. -/
theorem hamelFunction_of_const_on_basis_bijective_compl {H H' : Set ℝ}
    (hH : IsRealHamelBasis H) (hH' : IsRealHamelBasis H') {f : ℝ → ℝ}
    (hbij : BijOn f Hᶜ H') (hconst : ∀ x ∈ H, f x = f 0) :
    IsHamelFunction f ∧ range f = H' := by
  have h0_compl : (0 : ℝ) ∈ Hᶜ := zero_notMem_of_isRealHamelBasis hH
  have hf0 : f 0 ∈ H' := hbij.mapsTo h0_compl
  have hrng : range f = H' := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ H
      · rw [hconst x hx]
        exact hf0
      · exact hbij.mapsTo hx
    · intro hy
      rcases hbij.surjOn hy with ⟨x, _, rfl⟩
      exact mem_range_self x
  have hlif : IsLIF f := by
    rw [isLIF_iff_linearIndependent, linearIndependent_iff']
    intro s c hsum
    have h1 : ∑ x ∈ s, c x • x = 0 := by
      rw [← fst_sum_smul_pair s c (fun x => x) f, hsum]
      rfl
    have h2 : ∑ x ∈ s, c x • f x = 0 := by
      rw [← snd_sum_smul_pair s c (fun x => x) f, hsum]
      rfl
    classical
    let P : ℝ → Prop := fun x => x ∈ H ∨ x = 0
    have hs_split := (Finset.sum_filter_add_sum_filter_not s P (fun x => c x • f x)).symm
    have hP_const : ∑ x ∈ s.filter P, c x • f x = (∑ x ∈ s.filter P, c x) • f 0 := by
      rw [← sum_rat_smul_const (s.filter P) c (f 0)]
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with hxH | rfl
      · rw [hconst x hxH]
      · rfl
    let S_rem := s.filter (fun x => ¬ P x)
    let idx_fn : Option S_rem → H' :=
      Option.elim' ⟨f 0, hf0⟩ (fun x => ⟨f x.1, hbij.mapsTo fun hxH =>
        (Finset.mem_filter.mp x.2).2 (Or.inl hxH)⟩)
    have hidx_inj : Injective idx_fn := by
      rintro (_ | a) (_ | b) hab
      · rfl
      · have hval : f 0 = f b.1 := Subtype.ext_iff.mp hab
        have hb_compl : b.1 ∈ Hᶜ := fun hxH => (Finset.mem_filter.mp b.2).2 (Or.inl hxH)
        have hb0 : (0 : ℝ) = b.1 := hbij.injOn h0_compl hb_compl hval
        exact False.elim ((Finset.mem_filter.mp b.2).2 (Or.inr hb0.symm))
      · have hval : f a.1 = f 0 := Subtype.ext_iff.mp hab
        have ha_compl : a.1 ∈ Hᶜ := fun hxH => (Finset.mem_filter.mp a.2).2 (Or.inl hxH)
        have ha0 : a.1 = 0 := hbij.injOn ha_compl h0_compl hval
        exact False.elim ((Finset.mem_filter.mp a.2).2 (Or.inr ha0))
      · have hval : f a.1 = f b.1 := Subtype.ext_iff.mp hab
        have ha_compl : a.1 ∈ Hᶜ := fun hxH => (Finset.mem_filter.mp a.2).2 (Or.inl hxH)
        have hb_compl : b.1 ∈ Hᶜ := fun hxH => (Finset.mem_filter.mp b.2).2 (Or.inl hxH)
        exact congrArg some (Subtype.ext (hbij.injOn ha_compl hb_compl hval))
    have hli_opt : LinearIndependent ℚ (fun o => (idx_fn o : ℝ)) :=
      hH'.1.linearIndependent.comp idx_fn hidx_inj
    rw [Fintype.linearIndependent_iff] at hli_opt
    let coeff_opt : Option S_rem → ℚ :=
      Option.elim' (∑ x ∈ s.filter P, c x) (fun x => c x.1)
    have hopt_sum : ∑ o : Option S_rem, coeff_opt o • (idx_fn o : ℝ) = 0 := by
      rw [Fintype.sum_option]
      simp only [coeff_opt, idx_fn, Option.elim'_none, Option.elim'_some]
      have hrem_eq : ∑ x : S_rem, c x.1 • f x.1 = ∑ x ∈ S_rem, c x • f x := by
        rw [Finset.univ_eq_attach, Finset.sum_attach S_rem (fun x => c x • f x)]
      rw [hrem_eq, ← hP_const, ← hs_split]
      exact h2
    have hcoeff_zero := hli_opt coeff_opt hopt_sum
    have hP_sum_zero : ∑ x ∈ s.filter P, c x = 0 := by
      simpa [coeff_opt] using hcoeff_zero none
    have hrem_zero : ∀ x ∈ S_rem, c x = 0 := fun x hx => by
      simpa [coeff_opt] using hcoeff_zero (some ⟨x, hx⟩)
    have h_on_H : ∑ x ∈ s.filter (· ∈ H), c x • x = 0 := by
      have hs1 := (Finset.sum_filter_add_sum_filter_not s (· ∈ H) (fun x => c x • x)).symm
      have hoff0 : ∑ x ∈ s.filter (· ∉ H), c x • x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hxs, hxH⟩
          by_cases hx0 : x = 0
          · simp [hx0]
          · have hcx : c x = 0 :=
              hrem_zero x (Finset.mem_filter.mpr ⟨hxs, by simp [P, hxH, hx0]⟩)
            simp [hcx]
      rw [hs1, hoff0, add_zero] at h1
      exact h1
    let T_H := s.filter (· ∈ H)
    let f_H : T_H → H := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    have hf_H_inj : Injective f_H := by
      intro a b hab
      have hv : (f_H a : ℝ) = (f_H b : ℝ) := congrArg Subtype.val hab
      exact Subtype.ext hv
    have hli_H : LinearIndependent ℚ (fun x : T_H => x.1) :=
      hH.1.linearIndependent.comp f_H hf_H_inj
    rw [Fintype.linearIndependent_iff] at hli_H
    have hsub_H : ∑ x : T_H, c x.1 • x.1 = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach T_H (fun x => c x • x)]
      exact h_on_H
    have hH_zero : ∀ x ∈ s, x ∈ H → c x = 0 := fun x hxs hxH =>
      hli_H (fun y => c y.1) hsub_H ⟨x, Finset.mem_filter.mpr ⟨hxs, hxH⟩⟩
    intro x hxs
    by_cases hxH : x ∈ H
    · exact hH_zero x hxs hxH
    · by_cases hx0 : x = 0
      · subst hx0
        have hP_split : ∑ y ∈ s.filter P, c y =
            ∑ y ∈ s.filter (· ∈ H), c y + ∑ y ∈ s.filter (· = 0), c y := by
          rw [← Finset.sum_union]
          · congr 1
            ext y
            simp only [Finset.mem_filter, Finset.mem_union, P]
            exact and_or_left
          · rw [Finset.disjoint_left]
            intro y hyH hy0
            have hy_eq : y = 0 := (Finset.mem_filter.mp hy0).2
            exact zero_notMem_of_isRealHamelBasis hH (hy_eq ▸ (Finset.mem_filter.mp hyH).2)
        have hH_c_zero : ∑ y ∈ s.filter (· ∈ H), c y = 0 :=
          Finset.sum_eq_zero fun y hy =>
            hH_zero y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
        have h0_singleton : s.filter (· = 0) = {0} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hxs, h⟩⟩
        rw [hP_split, hH_c_zero, zero_add, h0_singleton, Finset.sum_singleton] at hP_sum_zero
        exact hP_sum_zero
      · exact hrem_zero x (Finset.mem_filter.mpr ⟨hxs, by simp [P, hxH, hx0]⟩)
  refine ⟨?_, hrng⟩
  rw [isHamelFunction_iff_vertical_mem_span hlif]
  have h_horiz : ∀ u : ℝ, (u, 0) ∈ span ℚ (fnGraph f) := by
    have hle : (⊤ : Submodule ℚ ℝ) ≤
        (span ℚ (fnGraph f)).comap (LinearMap.inl ℚ ℝ ℝ) := by
      rw [← hH.2, span_le]
      intro h hh
      change (h, 0) ∈ span ℚ (fnGraph f)
      have hp1 : (h, f h) ∈ span ℚ (fnGraph f) := subset_span (pair_mem_fnGraph f h)
      have hp0 : (0, f 0) ∈ span ℚ (fnGraph f) := subset_span (pair_mem_fnGraph f 0)
      rw [hconst h hh] at hp1
      simpa using Submodule.sub_mem _ hp1 hp0
    intro u
    exact hle trivial
  have h_vert : (⊤ : Submodule ℚ ℝ) ≤
      (span ℚ (fnGraph f)).comap (LinearMap.inr ℚ ℝ ℝ) := by
    rw [← hH'.2, span_le]
    intro y' hy'
    rcases hbij.surjOn hy' with ⟨x, _, rfl⟩
    change (0, f x) ∈ span ℚ (fnGraph f)
    have hpx : (x, f x) ∈ span ℚ (fnGraph f) := subset_span (pair_mem_fnGraph f x)
    have hx0 : (x, 0) ∈ span ℚ (fnGraph f) := h_horiz x
    simpa using Submodule.sub_mem _ hpx hx0
  intro z
  exact h_vert trivial

/-- **Matusik–Natkaniec Theorem 2.3** (cited at `main.tex:296`):
There exists a Hamel function $f : \mathbb{R} \to \mathbb{R}$ whose range is linearly independent
over $\mathbb{Q}$ (indeed, a Hamel basis of $\mathbb{R}$ over $\mathbb{Q}$). -/
theorem exists_hamelFunction_linearIndependent_range :
    ∃ f : ℝ → ℝ, IsHamelFunction f ∧ LinearIndepOn ℚ id (range f) := by
  classical
  rcases exists_isRealHamelBasis with ⟨H, hH⟩
  have hcard : #(Hᶜ : Set ℝ) = #H :=
    (card_compl_of_isRealHamelBasis hH).trans (card_of_isRealHamelBasis hH).symm
  let eqv : (Hᶜ : Set ℝ) ≃ H := Classical.choice (Cardinal.eq.mp hcard)
  have h0 : (0 : ℝ) ∉ H := zero_notMem_of_isRealHamelBasis hH
  let y₀ : ℝ := (eqv ⟨0, h0⟩ : ℝ)
  let f : ℝ → ℝ := fun x => if hx : x ∈ H then y₀ else (eqv ⟨x, hx⟩ : ℝ)
  have hf0 : f 0 = y₀ := by
    dsimp only [f]
    split_ifs
    rfl
  have hconst : ∀ x ∈ H, f x = f 0 := fun x hx => by
    rw [hf0]
    dsimp only [f]
    split_ifs
    rfl
  have hbij : BijOn f Hᶜ H := by
    refine ⟨fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_, fun y hy => ?_⟩
    · have hx' : x ∉ H := hx
      simp only [f, hx', ↓reduceDIte]
      exact (eqv ⟨x, hx'⟩).2
    · have hx₁' : x₁ ∉ H := hx₁
      have hx₂' : x₂ ∉ H := hx₂
      have heq' : (eqv ⟨x₁, hx₁'⟩ : ℝ) = (eqv ⟨x₂, hx₂'⟩ : ℝ) := by
        simpa [f, hx₁', hx₂'] using heq
      exact congrArg Subtype.val (eqv.injective (Subtype.ext heq'))
    · refine ⟨(eqv.symm ⟨y, hy⟩).1, (eqv.symm ⟨y, hy⟩).2, ?_⟩
      have hx : (eqv.symm ⟨y, hy⟩).1 ∉ H := (eqv.symm ⟨y, hy⟩).2
      simp [f, hx]
  rcases hamelFunction_of_const_on_basis_bijective_compl hH hH hbij hconst with ⟨hhf, hrng⟩
  exact ⟨f, hhf, hrng ▸ hH.1⟩

/-! ### Corollaries 1 and 2 (`main.tex:292-305`) -/

/-- **Corollary 1** (`\label{stale}`, `main.tex:292-297`):
Every constant function $g : \mathbb{R} \to \mathbb{R}$ is a composition $h \circ f$ of two
Hamel functions. -/
theorem constant_eq_comp_two_hamelFunctions {g : ℝ → ℝ} (hg : ∃ c : ℝ, ∀ x : ℝ, g x = c) :
    ∃ h f : ℝ → ℝ, IsHamelFunction h ∧ IsHamelFunction f ∧ g = h ∘ f := by
  rcases hg with ⟨c, hc⟩
  rcases exists_hamelFunction_linearIndependent_range with ⟨f, hf, hli⟩
  rcases exists_hamelFunction_extending_linearIndependent hli (fun _ => c) with ⟨h, hh, h_ext⟩
  refine ⟨h, f, hh, hf, ?_⟩
  ext x
  calc
    g x = c := hc x
    _ = h (f x) := (h_ext ⟨f x, mem_range_self x⟩).symm

/-- Specialized statement of **Corollary 1** (`\label{stale}`, `main.tex:292-294`) for
`Function.const ℝ c`. -/
theorem const_eq_comp_two_hamelFunctions (c : ℝ) :
    ∃ h f : ℝ → ℝ, IsHamelFunction h ∧ IsHamelFunction f ∧ Function.const ℝ c = h ∘ f :=
  constant_eq_comp_two_hamelFunctions ⟨c, fun _ => rfl⟩

/-- **Corollary 2** (`main.tex:299-305`):
If $g : \mathbb{R} \to \mathbb{R}$ and there exists a Hamel basis $H$ of $\mathbb{R}$ over
$\mathbb{Q}$ such that $g|_{H \cup \{0\}}$ is constant, then $g$ is a composition $h \circ f$ of
two Hamel functions. -/
theorem eq_comp_two_hamelFunctions_of_const_on_hamelBasis_insert_zero {g : ℝ → ℝ} {H : Set ℝ}
    (hH : IsRealHamelBasis H) (hconst : ∀ x ∈ insert (0 : ℝ) H, g x = g 0) :
    ∃ h f : ℝ → ℝ, IsHamelFunction h ∧ IsHamelFunction f ∧ g = h ∘ f := by
  classical
  rcases exists_isRealHamelBasis with ⟨H', hH'⟩
  have hcard : #(Hᶜ : Set ℝ) = #H' :=
    (card_compl_of_isRealHamelBasis hH).trans (card_of_isRealHamelBasis hH').symm
  let eqv : (Hᶜ : Set ℝ) ≃ H' := Classical.choice (Cardinal.eq.mp hcard)
  have h0 : (0 : ℝ) ∉ H := zero_notMem_of_isRealHamelBasis hH
  let y₀ : H' := eqv ⟨0, h0⟩
  let f : ℝ → ℝ := fun x => if hx : x ∈ H then (y₀ : ℝ) else (eqv ⟨x, hx⟩ : ℝ)
  have hf0 : f 0 = (y₀ : ℝ) := by
    dsimp only [f]
    split_ifs
    rfl
  have hf_const : ∀ x ∈ H, f x = f 0 := fun x hx => by
    rw [hf0]
    dsimp only [f]
    split_ifs
    rfl
  have hf_bij : BijOn f Hᶜ H' := by
    refine ⟨fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_, fun y hy => ?_⟩
    · have hx' : x ∉ H := hx
      simp only [f, hx', ↓reduceDIte]
      exact (eqv ⟨x, hx'⟩).2
    · have hx₁' : x₁ ∉ H := hx₁
      have hx₂' : x₂ ∉ H := hx₂
      have heq' : (eqv ⟨x₁, hx₁'⟩ : ℝ) = (eqv ⟨x₂, hx₂'⟩ : ℝ) := by
        simpa [f, hx₁', hx₂'] using heq
      exact congrArg Subtype.val (eqv.injective (Subtype.ext heq'))
    · refine ⟨(eqv.symm ⟨y, hy⟩).1, (eqv.symm ⟨y, hy⟩).2, ?_⟩
      have hx : (eqv.symm ⟨y, hy⟩).1 ∉ H := (eqv.symm ⟨y, hy⟩).2
      simp [f, hx]
  rcases hamelFunction_of_const_on_basis_bijective_compl hH hH' hf_bij hf_const with ⟨hf_hf, _⟩
  let h₀ : H' → ℝ := fun y => g (eqv.symm y).1
  rcases exists_hamelFunction_extending_linearIndependent hH'.1 h₀ with ⟨h, hh_hf, hh_ext⟩
  refine ⟨h, f, hh_hf, hf_hf, ?_⟩
  ext x
  by_cases hx : x ∈ H
  · have hfx : f x = y₀.1 := by simp [f, hx]
    have hh_y0 : h y₀.1 = g 0 := by
      have hsymm : eqv.symm y₀ = ⟨0, h0⟩ := eqv.symm_apply_apply ⟨0, h0⟩
      simpa [h₀, hsymm] using hh_ext y₀
    calc
      g x = g 0 := hconst x (mem_insert_of_mem 0 hx)
      _ = h y₀.1 := hh_y0.symm
      _ = (h ∘ f) x := by simp [hfx]
  · have hfx : f x = (eqv ⟨x, hx⟩).1 := by simp [f, hx]
    have hh_fx : h (eqv ⟨x, hx⟩).1 = g x := by
      simpa [h₀] using hh_ext (eqv ⟨x, hx⟩)
    calc
      g x = h (eqv ⟨x, hx⟩).1 := hh_fx.symm
      _ = (h ∘ f) x := by simp [hfx]

end Papers.arxiv_2306_12445
