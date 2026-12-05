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

public import Papers.arxiv_2305_17466.PosetIntersection

/-!
# Antichain Valuations $\val_{\mathbf{p}, A}$ and Invariance of $c(\mathbf{p})$ and $R(\mathbf{p})$

This module formalizes the antichain valuation $\val_{\mathbf{p}, A} : c(\mathbf{p}) \to B_0$,
the key evaluation identity $\val_{\mathbf{p}, A}(\mathbf{p}) = e_{12}$, existence of maximal
antichains in $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$, and the first two
invariants of Lemma 6 ($c(\mathbf{p}) = c(\mathbf{q})$ and $R(\mathbf{p}) = R(\mathbf{q})$) from
Section 2 of Vyacheslav Yu. Shaprynskiǐ, *Semiring identities in the semigroup $B_0$*
(`arXiv:2305.17466`).

## Main declarations

- `antichainVal`, `antichainVal_eq_e12_of_mem`, `antichainVal_eq_e11_of_not_mem`,
  `antichainVal_eq_e22_of_succ`, `realize_antichainVal_eq_e12`, `exists_isMaxAntichain_superset`.
- `lemma6_case2_val_counterexample`, `varFinset_eq_of_satisfies_brandtB0`,
  `rareLetters_eq_of_satisfies_brandtB0`.

## Source correspondence

- Source: `main.tex` (`arXiv:2305.17466`).
- Antichain valuation $\val_{\mathbf{p}, A}$ (lines 268–278): `antichainVal`,
  `realize_antichainVal_eq_e12`.
- Lemma 6(1)–(2) (`\label{isomorphism}`, lines 257–289): `varFinset_eq_of_satisfies_brandtB0`,
  `rareLetters_eq_of_satisfies_brandtB0`.

## Formalization notes

- In Lemma 6, Case 2 (`\label{isomorphism}`, lines 300–303), the proof forms
  $I = \{z \in R(\mathbf{q}) \mid x \not\xrightarrow{\mathbf{q}} z\} \cup \{x\}$ and takes its
  maximal elements $M$, asserting $M \subseteq R(\mathbf{q})$ and $\val_{\mathbf{q}, M}(\mathbf{q})
  = e_{12}$. On $\mathbf{q} = y x^2 c + y c$, $M = \{x\} \not\subseteq R(\mathbf{q})$ and
  $\val_{\mathbf{q}, M}(\mathbf{q}) = 0 \neq e_{12}$ (`lemma6_case2_val_counterexample`).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

namespace Papers.arxiv_2305_17466

section AntichainVal

variable {α : Type u}

/-! ### Antichain Valuation $\val_{\mathbf{p}, A}$ and Evaluation Helpers -/

/-- The valuation $\val_{\mathbf{p}, A} : \alpha \to B_0$ associated with a maximal antichain $A$
in $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ (lines 269–273). -/
noncomputable def antichainVal [DecidableEq α] (p : addIdempSemiring.Term α)
    (A : Set (RarePoset p)) (x : α) : BrandtB0 := by
  classical
  exact if ∃ hr : x ∈ rareLetters p, (⟨x, hr⟩ : RarePoset p) ∈ A then .e12
  else if ∃ y ∈ A, Precedes p x y.1 then .e11
  else .e22

/-- Definitional characterization of `antichainVal`. -/
theorem antichainVal_def [DecidableEq α] (p : addIdempSemiring.Term α)
    (A : Set (RarePoset p)) (x : α) :
    antichainVal p A x =
      by classical
         exact if ∃ hr : x ∈ rareLetters p, (⟨x, hr⟩ : RarePoset p) ∈ A then .e12
         else if ∃ y ∈ A, Precedes p x y.1 then .e11
         else .e22 := rfl

/-- Elements of $A$ evaluate to $e_{12}$ under $\val_{\mathbf{p}, A}$. -/
theorem antichainVal_eq_e12_of_mem [DecidableEq α] {p : addIdempSemiring.Term α}
    {A : Set (RarePoset p)} {y : RarePoset p} (hy : y ∈ A) :
    antichainVal p A y.1 = .e12 := by
  classical
  simp only [antichainVal, ite_eq_left_iff]
  exact fun h ↦ (h ⟨y.2, hy⟩).elim

/-- Elements outside $A$ that precede some element of $A$ evaluate to $e_{11}$ under
$\val_{\mathbf{p}, A}$. -/
theorem antichainVal_eq_e11_of_not_mem [DecidableEq α] {p : addIdempSemiring.Term α}
    {A : Set (RarePoset p)} {x : α}
    (hx : ∀ hr : x ∈ rareLetters p, (⟨x, hr⟩ : RarePoset p) ∉ A)
    (hpre : ∃ y ∈ A, Precedes p x y.1) :
    antichainVal p A x = .e11 := by
  classical
  simp [antichainVal, hx, hpre]

/-- Letters strictly succeeding an element of an antichain $A$ evaluate to $e_{22}$ under
$\val_{\mathbf{p}, A}$. -/
theorem antichainVal_eq_e22_of_succ [DecidableEq α] {p : addIdempSemiring.Term α}
    {A : Set (RarePoset p)} (hA : IsAntichain (fun a b : RarePoset p ↦ a ≤ b) A)
    {y : RarePoset p} (hy : y ∈ A) {x : α} (hyx : Precedes p y.1 x) (hne : y.1 ≠ x) :
    antichainVal p A x = .e22 := by
  classical
  have h1 : ∀ hr : x ∈ rareLetters p, (⟨x, hr⟩ : RarePoset p) ∉ A := by
    intro hr hxA
    let x' : RarePoset p := ⟨x, hr⟩
    have hyx' : y ≠ x' := fun h ↦ hne (congrArg Subtype.val h)
    exact hA hy hxA hyx' hyx
  have h2 : ¬ ∃ z ∈ A, Precedes p x z.1 := by
    rintro ⟨z, hzA, hxz⟩
    have hyz : y ≤ z := precedes_trans hyx hxz
    have heq : y = z := by
      by_contra hyz_ne
      exact hA hy hzA hyz_ne hyz
    have hxy : Precedes p x y.1 := heq ▸ hxz
    exact hne (precedes_antisymm_of_isRare (mem_rareLetters.mp y.2) hyx hxy)
  simp [antichainVal, h1, h2]

private lemma finsetSum_brandtB0_eq_of_forall {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → BrandtB0) (c : BrandtB0) (hc : ∀ i ∈ S, f i = c) :
    finsetSum S hS f = c := by
  have hSne : S.Nonempty := hS
  rcases hS with ⟨i₀, hi₀⟩
  exact natLE_antisymm
    ((finsetSum_natLE_iff hSne f).mpr fun i hi ↦ by rw [hc i hi])
    (hc i₀ hi₀ ▸ natLE_finsetSum hSne f hi₀)

private lemma finsetSum_brandtB0_eq_zero_of_exists {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → BrandtB0) (hex : ∃ i ∈ S, f i = .zero) :
    finsetSum S hS f = .zero := by
  rcases hex with ⟨i₀, hi₀, hz⟩
  have hle : natLE (finsetSum S hS f) .zero :=
    (finsetSum_natLE_iff hS f).mpr fun i _ ↦ by
      cases f i <;> rfl
  exact natLE_antisymm hle (hz ▸ natLE_finsetSum hS f hi₀)

/-- If every letter of `w` evaluates to `e11`, then `w.toTerm.realize v = .e11`. -/
theorem realize_toTerm_eq_e11_of_forall (w : FreeSemigroup α) (v : α → BrandtB0)
    (hall : ∀ x ∈ w.toList, v x = .e11) :
    w.toTerm.realize v = .e11 := by
  rw [FreeSemigroup.realize_toTerm, BrandtB0.lift_eq_listProd, BrandtB0.listProd_eq_e11_iff]
  intro c hc
  rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
  exact hall x hx

/-- If some letter of `w` evaluates to `zero`, then `w.toTerm.realize v = .zero`. -/
theorem realize_toTerm_eq_zero_of_exists_zero (w : FreeSemigroup α) (v : α → BrandtB0)
    (hex : ∃ x ∈ w.toList, v x = .zero) :
    w.toTerm.realize v = .zero := by
  rw [FreeSemigroup.realize_toTerm, BrandtB0.lift_eq_listProd]
  rcases hex with ⟨x, hx, hzx⟩
  have hmem : BrandtB0.zero ∈ w.toList.map v := List.mem_map.mpr ⟨x, hx, hzx⟩
  have hne : w.toList.map v ≠ [] := List.ne_nil_of_mem hmem
  cases hz : listProd (w.toList.map v) hne with
  | zero => rfl
  | e11 =>
    have h11 := (BrandtB0.listProd_eq_e11_iff _ hne).mp hz .zero hmem
    cases h11
  | e22 =>
    have h22 := (BrandtB0.listProd_eq_e22_iff _ hne).mp hz .zero hmem
    cases h22
  | e12 =>
    rcases (BrandtB0.listProd_eq_e12_iff _ hne).mp hz with ⟨s₁, s₂, hsplit, h1, h2⟩
    rw [hsplit] at hmem
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with h | h | h
    · exact absurd (h1 .zero h) (by decide)
    · cases h
    · exact absurd (h2 .zero h) (by decide)

private lemma realize_toTerm_eq_zero_of_e12_mem_and_not_e12 (w : FreeSemigroup α)
    (v : α → BrandtB0) (hmem : BrandtB0.e12 ∈ w.toList.map v)
    (hnot12 : ∀ (hne : w.toList.map v ≠ []), listProd (w.toList.map v) hne ≠ .e12) :
    w.toTerm.realize v = .zero := by
  rw [FreeSemigroup.realize_toTerm, BrandtB0.lift_eq_listProd]
  have hne : w.toList.map v ≠ [] := List.ne_nil_of_mem hmem
  cases hz : listProd (w.toList.map v) hne with
  | zero => rfl
  | e11 => exact absurd ((BrandtB0.listProd_eq_e11_iff _ hne).mp hz .e12 hmem) (by decide)
  | e22 => exact absurd ((BrandtB0.listProd_eq_e22_iff _ hne).mp hz .e12 hmem) (by decide)
  | e12 => exact absurd hz (hnot12 hne)

/-- If `x` occurs before `y` in `w` and both evaluate to `e12`, then
`w.toTerm.realize v = .zero`. -/
theorem realize_toTerm_eq_zero_of_occursBefore_e12_e12 (w : FreeSemigroup α)
    (v : α → BrandtB0) {x y : α} (hocc : OccursBefore w x y)
    (hx : v x = .e12) (hy : v y = .e12) :
    w.toTerm.realize v = .zero := by
  rcases hocc with ⟨l₁, l₂, l₃, hw_eq⟩
  have hl : w.toList.map v =
      l₁.map v ++ [.e12] ++ l₂.map v ++ [.e12] ++ l₃.map v := by
    simp [hw_eq, hx, hy, List.append_assoc]
  refine realize_toTerm_eq_zero_of_e12_mem_and_not_e12 w v (by simp [hl]) fun hne hz ↦ ?_
  rcases (BrandtB0.listProd_eq_e12_iff _ hne).mp hz with ⟨s₁, s₂, hsplit, h1, h2⟩
  rw [hl] at hsplit
  have hs1_no : BrandtB0.e12 ∉ s₁ := fun h ↦ absurd (h1 .e12 h) (by decide)
  have hs2_no : BrandtB0.e12 ∉ s₂ := fun h ↦ absurd (h2 .e12 h) (by decide)
  have hcnt := congrArg (List.count BrandtB0.e12) hsplit
  simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
    List.count_eq_zero.mpr hs1_no, List.count_eq_zero.mpr hs2_no] at hcnt
  omega

/-- If `x` occurs before `y` in `w` with `v x = e22` and `v y = e12`, then
`w.toTerm.realize v = .zero`. -/
theorem realize_toTerm_eq_zero_of_occursBefore_e22_e12 (w : FreeSemigroup α)
    (v : α → BrandtB0) {x y : α} (hocc : OccursBefore w x y)
    (hx : v x = .e22) (hy : v y = .e12) :
    w.toTerm.realize v = .zero := by
  rcases hocc with ⟨l₁, l₂, l₃, hw_eq⟩
  have hl : w.toList.map v =
      l₁.map v ++ [.e22] ++ l₂.map v ++ [.e12] ++ l₃.map v := by
    simp [hw_eq, hx, hy, List.append_assoc]
  refine realize_toTerm_eq_zero_of_e12_mem_and_not_e12 w v (by simp [hl]) fun hne hz ↦ ?_
  rcases (BrandtB0.listProd_eq_e12_iff _ hne).mp hz with ⟨s₁, s₂, hsplit, h1, h2⟩
  rw [hl] at hsplit
  have hs2_no : BrandtB0.e12 ∉ s₂ := fun h ↦ absurd (h2 .e12 h) (by decide)
  have h1' : (l₁.map v ++ [BrandtB0.e22] ++ l₂.map v) ++ (.e12 :: l₃.map v) =
      s₁ ++ (.e12 :: s₂) := by simpa [List.append_assoc] using hsplit
  have hlen_le : (l₁.map v ++ [BrandtB0.e22] ++ l₂.map v).length ≤ s₁.length := by
    by_contra hgt
    have hgt' : s₁.length < (l₁.map v ++ [BrandtB0.e22] ++ l₂.map v).length := Nat.not_le.mp hgt
    have hidx := congrArg (fun l ↦ l[s₁.length]?) h1'
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_append_left hgt'] at hidx
    have hmem12 : BrandtB0.e12 ∈ l₁.map v ++ [BrandtB0.e22] ++ l₂.map v :=
      List.mem_of_getElem? hidx
    have hs1_no : BrandtB0.e12 ∉ s₁ := fun h ↦ absurd (h1 .e12 h) (by decide)
    have hcnt := congrArg (List.count BrandtB0.e12) h1'
    simp [List.count_append, List.count_eq_zero.mpr hs1_no, List.count_eq_zero.mpr hs2_no] at hcnt
    have hc_pos : 0 < List.count BrandtB0.e12 (l₁.map v) +
        List.count BrandtB0.e12 (l₂.map v) := by
      simpa [List.count_append] using List.count_pos_iff.mpr hmem12
    omega
  have h1'' : (l₁.map v) ++ (.e22 :: (l₂.map v ++ .e12 :: l₃.map v)) =
      s₁ ++ (.e12 :: s₂) := by simpa [List.append_assoc] using hsplit
  have hidx0 := congrArg (fun l ↦ l[(l₁.map v).length]?) h1''
  have hlt_s1 : (l₁.map v).length < s₁.length := by
    have : (l₁.map v ++ [BrandtB0.e22] ++ l₂.map v).length =
        (l₁.map v).length + 1 + (l₂.map v).length := by simp; omega
    omega
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_append_left hlt_s1] at hidx0
  have hmem22 : BrandtB0.e22 ∈ s₁ := List.mem_of_getElem? hidx0.symm
  exact absurd (h1 .e22 hmem22) (by decide)

/-- If `x` occurs before `y` in `w` with `v x = e12` and `v y ≠ e22`, then
`w.toTerm.realize v = .zero`. -/
theorem realize_toTerm_eq_zero_of_occursBefore_e12_ne_e22 (w : FreeSemigroup α)
    (v : α → BrandtB0) {x y : α} (hocc : OccursBefore w x y)
    (hx : v x = .e12) (hy : v y ≠ .e22) :
    w.toTerm.realize v = .zero := by
  rcases hocc with ⟨l₁, l₂, l₃, hw_eq⟩
  have hl : w.toList.map v =
      l₁.map v ++ [.e12] ++ l₂.map v ++ [v y] ++ l₃.map v := by
    simp [hw_eq, hx, List.append_assoc]
  refine realize_toTerm_eq_zero_of_e12_mem_and_not_e12 w v (by simp [hl]) fun hne hz ↦ ?_
  rcases (BrandtB0.listProd_eq_e12_iff _ hne).mp hz with ⟨s₁, s₂, hsplit, h1, h2⟩
  rw [hl] at hsplit
  have hs1_no : BrandtB0.e12 ∉ s₁ := fun h ↦ absurd (h1 .e12 h) (by decide)
  have hs2_no : BrandtB0.e12 ∉ s₂ := fun h ↦ absurd (h2 .e12 h) (by decide)
  have h1' : (l₁.map v) ++ (.e12 :: (l₂.map v ++ [v y] ++ l₃.map v)) =
      s₁ ++ (.e12 :: s₂) := by simpa [List.append_assoc] using hsplit
  have hlen : (l₁.map v).length = s₁.length := by
    by_contra hne_len
    rcases Nat.lt_trichotomy (l₁.map v).length s₁.length with hlt | heq | hgt
    · have hidx := congrArg (fun l ↦ l[(l₁.map v).length]?) h1'
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt] at hidx
      exact hs1_no (List.mem_of_getElem? hidx.symm)
    · exact hne_len heq
    · have hidx := congrArg (fun l ↦ l[s₁.length]?) h1'
      rw [List.getElem?_append_left hgt,
        List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] at hidx
      have hmem12 : BrandtB0.e12 ∈ l₁.map v := List.mem_of_getElem? hidx
      have hcnt := congrArg (List.count BrandtB0.e12) h1'
      simp [List.count_append, List.count_eq_zero.mpr hs1_no, List.count_eq_zero.mpr hs2_no]
        at hcnt
      have hc_pos : 0 < (l₁.map v).count BrandtB0.e12 := List.count_pos_iff.mpr hmem12
      omega
  have hright : l₂.map v ++ [v y] ++ l₃.map v = s₂ :=
    (List.cons.inj (List.append_inj_right h1' hlen)).2
  have hmem_vy : v y ∈ s₂ := hright ▸ (by simp)
  exact (hy (h2 (v y) hmem_vy)).elim

/-- For any non-degenerate polynomial $\mathbf{p}$ and any maximal antichain $A$ in
$(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$, we have
$\val_{\mathbf{p}, A}(\mathbf{p}) = e_{12}$ (line 275). -/
theorem realize_antichainVal_eq_e12 [DecidableEq α] {p : addIdempSemiring.Term α}
    (hnd : ¬ IsDegenerate p) {A : Set (RarePoset p)}
    (hA : IsMaxAntichain (fun a b : RarePoset p ↦ a ≤ b) A) :
    p.realize (antichainVal p A) = .e12 := by
  classical
  rw [realize_eq_finsetSum_wordSupport]
  refine finsetSum_brandtB0_eq_of_forall p.wordSupport p.wordSupport_nonempty _ .e12 fun w hw ↦ ?_
  have hC : IsMaxChain (fun a b : RarePoset p ↦ a ≤ b) {a : RarePoset p | a.1 ∈ w.vars} :=
    rareLetters_inter_vars_isMaxChain hnd (sigmaLe_of_mem_wordSupport hw)
  rcases maxChain_inter_maxAntichain_nonempty hnd hC hA with ⟨y, hyC, hyA⟩
  have hy_mem : y.1 ∈ w.toList := FreeSemigroup.mem_vars.mp hyC
  rcases List.append_of_mem hy_mem with ⟨l₁, l₂, hw_eq⟩
  have hy_not_l₁ : y.1 ∉ l₁ := by
    intro hyl1
    rcases List.append_of_mem hyl1 with ⟨s₁, s₂, hl1⟩
    exact (mem_rareLetters.mp y.2).2 w (sigmaLe_of_mem_wordSupport hw)
      ⟨s₁, s₂, l₂, by simp [hw_eq, hl1, List.append_assoc]⟩
  have hy_not_l₂ : y.1 ∉ l₂ := by
    intro hyl2
    rcases List.append_of_mem hyl2 with ⟨s₁, s₂, hl2⟩
    exact (mem_rareLetters.mp y.2).2 w (sigmaLe_of_mem_wordSupport hw)
      ⟨l₁, s₁, s₂, by simp [hw_eq, hl2, List.append_assoc]⟩
  rw [BrandtB0.lift_eq_listProd, BrandtB0.listProd_eq_e12_iff]
  refine ⟨l₁.map (antichainVal p A), l₂.map (antichainVal p A),
    by simp [hw_eq, antichainVal_eq_e12_of_mem hyA, List.append_assoc], ?_, ?_⟩
  · intro c hc
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    have hxy_ne : x ≠ y.1 := fun h ↦ hy_not_l₁ (h ▸ hx)
    rcases List.append_of_mem hx with ⟨s₁, s₂, hl1⟩
    have hxy_pre : Precedes p x y.1 :=
      Or.inr ⟨w, sigmaLe_of_mem_wordSupport hw, s₁, s₂, l₂, by simp [hw_eq, hl1, List.append_assoc]⟩
    refine antichainVal_eq_e11_of_not_mem (fun hr hxA ↦ ?_) ⟨y, hyA, hxy_pre⟩
    let x' : RarePoset p := ⟨x, hr⟩
    have hx'y : x' ≠ y := fun h ↦ hxy_ne (congrArg Subtype.val h)
    exact hA.1 hxA hyA hx'y hxy_pre
  · intro c hc
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    have hyx_ne : y.1 ≠ x := fun h ↦ hy_not_l₂ (h.symm ▸ hx)
    rcases List.append_of_mem hx with ⟨s₁, s₂, hl2⟩
    have hyx_pre : Precedes p y.1 x :=
      Or.inr ⟨w, sigmaLe_of_mem_wordSupport hw, l₁, s₁, s₂, by simp [hw_eq, hl2, List.append_assoc]⟩
    exact antichainVal_eq_e22_of_succ hA.1 hyA hyx_pre hyx_ne

/-! ### Existence of Maximal Antichains and Lemma 6(1)–(2) -/

/-- Every antichain in $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ extends to a
maximal antichain. -/
theorem exists_isMaxAntichain_superset [DecidableEq α] {p : addIdempSemiring.Term α}
    {S : Set (RarePoset p)} (hS : IsAntichain (fun a b : RarePoset p ↦ a ≤ b) S) :
    ∃ A : Set (RarePoset p), S ⊆ A ∧ IsMaxAntichain (fun a b : RarePoset p ↦ a ≤ b) A := by
  let fam : Set (Set (RarePoset p)) :=
    {A : Set (RarePoset p) | IsAntichain (fun a b : RarePoset p ↦ a ≤ b) A}
  obtain ⟨A, hSA, hmax⟩ := zorn_subset_nonempty fam (fun c hc hch _ ↦ by
    refine ⟨⋃₀ c, fun a ha b hb hab hle ↦ ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rcases Set.mem_sUnion.mp ha with ⟨A₁, hA₁c, haA₁⟩
    rcases Set.mem_sUnion.mp hb with ⟨A₂, hA₂c, hbA₂⟩
    rcases hch.total hA₁c hA₂c with h12 | h21
    · exact hc hA₂c (h12 haA₁) hbA₂ hab hle
    · exact hc hA₁c haA₁ (h21 hbA₂) hab hle) S hS
  refine ⟨A, hSA, hmax.prop, fun t ht hAt ↦ Set.Subset.antisymm hAt (hmax.le_of_ge ht hAt)⟩

/-- **Counterexample to the intermediate set $M$ in Lemma 6, Case 2** (`\label{isomorphism}`,
lines 300–303): on $\mathbf{q} = y x^2 c + y c$ (with $y = 0, x = 1, c = 2 : \mathrm{Fin}\,3$),
we have $R(\mathbf{q}) = \{y, c\}$, $x \notin R(\mathbf{q})$, and
$x \not\xrightarrow{\mathbf{q}} y$, so the paper's set
$I = \{z \in R(\mathbf{q}) \mid x \not\xrightarrow{\mathbf{q}} z\} \cup \{x\} = \{y, x\}$ has unique
maximal element $M = \{x\} \not\subseteq R(\mathbf{q})$, and evaluating $\val_{\mathbf{q}, M}$ on
$\mathbf{q}$ yields $0 \neq e_{12}$. -/
theorem lemma6_case2_val_counterexample :
    let y : addIdempSemiring.Term (Fin 3) := .var 0
    let x : addIdempSemiring.Term (Fin 3) := .var 1
    let c : addIdempSemiring.Term (Fin 3) := .var 2
    let q : addIdempSemiring.Term (Fin 3) :=
      addTerm (mulTerm (mulTerm y (powSuccTerm x 1)) c) (mulTerm y c)
    rareLetters q = {0, 2} ∧
      (1 : Fin 3) ∉ rareLetters q ∧
      ¬ Precedes q 1 0 ∧
      q.realize (fun z : Fin 3 ↦
        if z = 1 then BrandtB0.e12 else if z = 0 then .e11 else .e22) =
        BrandtB0.zero := by
  intro y x c q
  have hsound : ∀ {w : FreeSemigroup (Fin 3)}, SigmaLe q w.toTerm →
      SatisfiesEquation BrandtB0 (addTerm q w.toTerm) q := fun hw ↦
    Derives.sound (M := BrandtB0) (fun e he ↦ satisfies_sigmaFinEquations_brandtB0 e he) hw
  have h0_rare : IsRare q 0 := by
    refine ⟨by simp [q, y, x, c, Term.varFinset], fun w hw hocc ↦ ?_⟩
    have hv := hsound hw (fun z : Fin 3 ↦ if z = 0 then BrandtB0.e12 else .e22)
    have hq_val : q.realize (fun z : Fin 3 ↦ if z = 0 then BrandtB0.e12 else .e22) = .e12 := by
      decide
    have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e12_e12 w
      (fun z : Fin 3 ↦ if z = 0 then BrandtB0.e12 else .e22) hocc rfl rfl
    rw [realize_addTerm, hq_val, hw_zero] at hv
    cases hv
  have h2_rare : IsRare q 2 := by
    refine ⟨by simp [q, y, x, c, Term.varFinset], fun w hw hocc ↦ ?_⟩
    have hv := hsound hw (fun z : Fin 3 ↦ if z = 2 then BrandtB0.e12 else .e11)
    have hq_val : q.realize (fun z : Fin 3 ↦ if z = 2 then BrandtB0.e12 else .e11) = .e12 := by
      decide
    have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e12_e12 w
      (fun z : Fin 3 ↦ if z = 2 then BrandtB0.e12 else .e11) hocc rfl rfl
    rw [realize_addTerm, hq_val, hw_zero] at hv
    cases hv
  have h1_not_rare : ¬ IsRare q 1 := by
    intro h1
    have hw1 : SigmaLe q (FreeSemigroup.of (0 : Fin 3) * FreeSemigroup.of 1 *
        FreeSemigroup.of 1 * FreeSemigroup.of 2).toTerm :=
      sigmaLe_of_mem_wordSupport (by
        simp [q, y, x, c, Term.wordSupport_addTerm, Term.wordSupport_mulTerm,
          mul_assoc])
    exact h1.2 _ hw1 ⟨[0], [], [2], rfl⟩
  have hrare : rareLetters q = {0, 2} := by
    ext z
    fin_cases z <;> simp [mem_rareLetters, h0_rare, h2_rare, h1_not_rare]
  have hnot_pre : ¬ Precedes q 1 0 := by
    rintro (h | ⟨w, hw, hocc⟩)
    · cases h
    · have hv := hsound hw (fun z : Fin 3 ↦ if z = 0 then BrandtB0.e12 else .e22)
      have hq_val : q.realize (fun z : Fin 3 ↦ if z = 0 then BrandtB0.e12 else .e22) = .e12 := by
        decide
      have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e22_e12 w
        (fun z : Fin 3 ↦ if z = 0 then BrandtB0.e12 else .e22) hocc rfl rfl
      rw [realize_addTerm, hq_val, hw_zero] at hv
      cases hv
  refine ⟨hrare, by simp [hrare], hnot_pre, by decide⟩

/-- Soundness of `SigmaLe p q` in `BrandtB0`. -/
theorem satisfies_of_sigmaLe_brandtB0 {p q : addIdempSemiring.Term α}
    (hpq : SigmaLe p q) : SatisfiesEquation BrandtB0 (addTerm p q) p :=
  Derives.sound (M := BrandtB0) (fun e he ↦ satisfies_sigmaFinEquations_brandtB0 e he) hpq

private lemma varFinset_subset_of_satisfies_brandtB0 [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q) :
    p.varFinset ⊆ q.varFinset := by
  classical
  intro x hx
  by_contra hxq
  let v : α → BrandtB0 := fun z ↦ if z ∈ q.varFinset then .e11 else .zero
  have hq : q.realize v = .e11 := by
    rw [realize_eq_finsetSum_wordSupport]
    refine finsetSum_brandtB0_eq_of_forall q.wordSupport q.wordSupport_nonempty _ .e11
      fun w hw ↦ ?_
    rw [← FreeSemigroup.realize_toTerm]
    refine realize_toTerm_eq_e11_of_forall w v fun a ha ↦ ?_
    have haq : a ∈ q.varFinset := by
      rw [Term.varFinset_eq_biUnion_vars]
      exact Finset.mem_biUnion.mpr ⟨w, hw, FreeSemigroup.mem_vars.mpr ha⟩
    simp [v, haq]
  have hp : p.realize v = .zero := by
    rw [realize_eq_finsetSum_wordSupport]
    refine finsetSum_brandtB0_eq_zero_of_exists p.wordSupport p.wordSupport_nonempty _ ?_
    rw [Term.varFinset_eq_biUnion_vars, Finset.mem_biUnion] at hx
    rcases hx with ⟨w, hw, hxw⟩
    refine ⟨w, hw, ?_⟩
    rw [← FreeSemigroup.realize_toTerm]
    exact realize_toTerm_eq_zero_of_exists_zero w v
      ⟨x, FreeSemigroup.mem_vars.mp hxw, by simp [v, hxq]⟩
  have heq := h v
  rw [hp, hq] at heq
  cases heq

/-- **Lemma 6(1)** (`\label{isomorphism}`): If $B_0$ satisfies $\mathbf{p} \approx \mathbf{q}$,
then $c(\mathbf{p}) = c(\mathbf{q})$. -/
theorem varFinset_eq_of_satisfies_brandtB0 [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q) :
    p.varFinset = q.varFinset :=
  Finset.Subset.antisymm
    (varFinset_subset_of_satisfies_brandtB0 h)
    (varFinset_subset_of_satisfies_brandtB0 h.symm)

private lemma rareLetters_subset_of_satisfies_brandtB0 [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q) :
    rareLetters p ⊆ rareLetters q := by
  classical
  have hvars := varFinset_eq_of_satisfies_brandtB0 h
  intro x hx
  have hnd : ¬ IsDegenerate p := fun hdeg ↦ by
    have hx' := hx
    rw [hdeg] at hx'
    exact Finset.notMem_empty x hx'
  by_contra hxq
  obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset (p := p)
    (S := {(⟨x, hx⟩ : RarePoset p)})
    (Set.subsingleton_singleton.isAntichain (fun a b : RarePoset p ↦ a ≤ b))
  have hxA : (⟨x, hx⟩ : RarePoset p) ∈ A := hsubA (Set.mem_singleton _)
  have hp : p.realize (antichainVal p A) = .e12 := realize_antichainVal_eq_e12 hnd hA
  have hxq_var : x ∈ q.varFinset := hvars ▸ (mem_rareLetters.mp hx).1
  have hex : ∃ w : FreeSemigroup α, SigmaLe q w.toTerm ∧ OccursBefore w x x := by
    by_contra hno
    exact hxq (mem_rareLetters.mpr ⟨hxq_var, fun w hw hocc ↦ hno ⟨w, hw, hocc⟩⟩)
  rcases hex with ⟨w, hw, hocc⟩
  have hw_zero : w.toTerm.realize (antichainVal p A) = .zero :=
    realize_toTerm_eq_zero_of_occursBefore_e12_e12 w (antichainVal p A) hocc
      (antichainVal_eq_e12_of_mem hxA) (antichainVal_eq_e12_of_mem hxA)
  have hq_le := satisfies_of_sigmaLe_brandtB0 hw (antichainVal p A)
  rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hq_le
  have heq := h (antichainVal p A)
  rw [hp, ← hq_le] at heq
  cases heq

/-- **Lemma 6(2)** (`\label{isomorphism}`): If $B_0$ satisfies $\mathbf{p} \approx \mathbf{q}$,
then $R(\mathbf{p}) = R(\mathbf{q})$. -/
theorem rareLetters_eq_of_satisfies_brandtB0 [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q) :
    rareLetters p = rareLetters q :=
  Finset.Subset.antisymm
    (rareLetters_subset_of_satisfies_brandtB0 h)
    (rareLetters_subset_of_satisfies_brandtB0 h.symm)

end AntichainVal

end Papers.arxiv_2305_17466
