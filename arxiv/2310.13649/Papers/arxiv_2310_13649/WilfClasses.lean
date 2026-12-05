module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Long increasing subsequences
   and non-algebraicity", arXiv:2310.13649v2, https://arxiv.org/abs/2310.13649v2, DOI:
   https://doi.org/10.46298/dmtcs.12539. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Permutation.ShapeWilf
public import Papers.arxiv_2310_13649.FixingBijection
public import Papers.arxiv_2310_13649.LengthFiveAndGeneral

import PaperLib.Combinatorics.Derangements.Excedance
import Mathlib.Data.Finset.Sort

/-!
# Wilf-Equivalences for `Av(A_{k,k})`, `Av(B_{k,k})`, and `Av(A_{k,k,m})`

Formalization of Sections 4 and 5 of Miklos Bona's paper *Long increasing subsequences and
non-algebraicity* (`arXiv:2310.13649`, `DMTCS` vol. 26:1, doi `10.46298/dmtcs.12539`):

1. **Rightmost-descent lifting**
   (`isSetWilfEquivalent_patternA_patternAm_of_existsRToLMaxBijection`): turning any family of
   right-to-left-maximum-fixing bijections `Av_L(12...(k-1)) ≃ Av_L(m...1(m+1)...(k-1))` into a
   Wilf-equivalence between `Av(A_{k,k})` and `Av(A_{k,k,m})`.
2. **Section 4 (`thebees_wilf`, `thebees_nonalg`, `thebees_theorem`)**:
   Theorem `\label{thebees}`, proving Wilf-equivalence of `Av(A_{k,k})` and `Av(B_{k,k})` for
   all `k ≥ 4`, and non-algebraicity of `A_{B_{k,k}}(z)` for all odd `k ≥ 5`.
3. **Section 5 (`west_backelin_theorem`, `patternAm_nonalg_of_existsRToLMaxBijection`)**:
   Theorem `\label{west-backelin}` (`|Av_n(12...k)| = |Av_n(m(m-1)...21(m+1)...k)|` via
   `ShapeWilf`) and conditional non-algebraicity of `A_{A_{k,k,m}}(z)` under an affirmative answer
   to Question `\label{bijective}`.

## Source correspondence

Compiled source: `finallongtail_qed_right_aligned.tex`:
- Section 4 (lines 297-340): `thebees_wilf`, `thebees_nonalg`, `thebees_theorem`.
- Section 5 (lines 344-368): `west_backelin_theorem`,
  `isSetWilfEquivalent_patternA_patternAm_of_existsRToLMaxBijection`,
  `patternAm_nonalg_of_existsRToLMaxBijection`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2310_13649

/-! ### Rightmost-Descent Prefix Replacement and Wilf-Equivalence Lifting -/

section RightmostDescent

private theorem strictMono_of_descentSet_eq_empty {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h : ¬ ω.descentSet.Nonempty) : StrictMono ω := by
  intro x y hxy
  have hstep : ∀ (k : ℕ) (a : Fin n) (hak : a.val + k < n),
      ω a ≤ ω ⟨a.val + k, hak⟩ := by
    intro k
    induction k with
    | zero => intro a _; exact le_rfl
    | succ k ih =>
      intro a hak
      have hak' : a.val + k < n := by omega
      have hmid := ih a hak'
      let b : Fin n := ⟨a.val + k, hak'⟩
      have hb_nmem : b ∉ ω.descentSet := fun hb ↦ h ⟨b, hb⟩
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hb_nmem
      push Not at hb_nmem
      exact hmid.trans (hb_nmem hak)
  have hk_lt : x.val + (y.val - x.val) < n := by
    have := Fin.lt_def.mp hxy; have := y.isLt; omega
  have hle := hstep (y.val - x.val) x hk_lt
  have heq : (⟨x.val + (y.val - x.val), hk_lt⟩ : Fin n) = y := by
    ext; have := Fin.lt_def.mp hxy; dsimp; omega
  rw [heq] at hle
  exact lt_of_le_of_ne hle fun heqω ↦ hxy.ne (ω.injective heqω)

private theorem mem_avoidsSet_appendLastBelow_of_strictMono {n : ℕ}
    {ω : Equiv.Perm (Fin n)} (hsm : StrictMono ω) (q : PatternPerm) :
    ω ∈ avoidsSet n (appendLastBelowSet q : Set PatternPerm) := by
  rw [avoidsSet_appendLastBelowSet_iff]
  intro e _ j hj r
  have hle : e r ≤ e ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ :=
    e.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.isLt))
  exact hsm (hle.trans_lt hj)

private theorem strictMono_tail_of_max_descentSet {n : ℕ} {ω : Equiv.Perm (Fin n)}
    {hD : ω.descentSet.Nonempty} :
    let i := ω.descentSet.max' hD
    ∀ x y : Fin n, i < x → x < y → ω x < ω y := by
  intro i x y hix hxy
  have hstep : ∀ (k : ℕ) (a : Fin n), i < a → ∀ (hak : a.val + k < n),
      ω a ≤ ω ⟨a.val + k, hak⟩ := by
    intro k
    induction k with
    | zero => intro _ _ _; exact le_rfl
    | succ k ih =>
      intro a hia hak
      have hak' : a.val + k < n := by omega
      have hmid := ih a hia hak'
      let b : Fin n := ⟨a.val + k, hak'⟩
      have hib : i < b := lt_of_lt_of_le hia (Fin.le_def.mpr (Nat.le_add_right _ _))
      have hb_nmem : b ∉ ω.descentSet := fun hb ↦ hib.not_ge (Finset.le_max' _ b hb)
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hb_nmem
      push Not at hb_nmem
      exact hmid.trans (hb_nmem hak)
  have hk_lt : x.val + (y.val - x.val) < n := by
    have := Fin.lt_def.mp hxy; have := y.isLt; omega
  have hle := hstep (y.val - x.val) x hix hk_lt
  have heq : (⟨x.val + (y.val - x.val), hk_lt⟩ : Fin n) = y := by
    ext; have := Fin.lt_def.mp hxy; dsimp; omega
  rw [heq] at hle
  exact lt_of_le_of_ne hle fun heqω ↦ hxy.ne (ω.injective heqω)

private def prefixValSet {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.image fun x : Fin L ↦ ω ⟨x.val, lt_of_lt_of_le x.isLt hLn⟩

private theorem card_prefixValSet {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n)) :
    (prefixValSet hLn ω).card = L := by
  rw [prefixValSet, Finset.card_image_of_injective, Finset.card_fin]
  intro a b hab
  have hv := congrArg Fin.val (ω.injective hab)
  dsimp at hv
  exact Fin.ext hv

private noncomputable def extractPrefix {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin L) :=
  let P := prefixValSet hLn ω
  let hP : P.card = L := card_prefixValSet hLn ω
  let φ : Fin L → ↥P := fun x ↦
    ⟨ω ⟨x.val, lt_of_lt_of_le x.isLt hLn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ Fin.ext ?_, by rw [Fintype.card_fin, Fintype.card_coe, hP]⟩
    have hv := congrArg Fin.val (ω.injective (congrArg Subtype.val hab))
    dsimp at hv
    exact hv
  (Equiv.ofBijective φ hφ_bij).trans (P.orderIsoOfFin hP).toEquiv.symm

private noncomputable def replacePrefix {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n))
    (newPref : Equiv.Perm (Fin L)) : Equiv.Perm (Fin n) :=
  let P := prefixValSet hLn ω
  let hP : P.card = L := card_prefixValSet hLn ω
  let f : Fin n → Fin n := fun x ↦
    if hx : x.val < L then P.orderEmbOfFin hP (newPref ⟨x.val, hx⟩) else ω x
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x.val < L <;> by_cases hy : y.val < L
    · dsimp only [f] at hxy
      rw [dite_eq_left hx, dite_eq_left hy] at hxy
      have h1 := newPref.injective ((P.orderEmbOfFin hP).injective hxy)
      have hv := congrArg Fin.val h1
      dsimp at hv
      exact Fin.ext hv
    · have hmem : f x ∈ P := by
        dsimp only [f]; rw [dite_eq_left hx]; exact Finset.orderEmbOfFin_mem _ _ _
      have hwy : f y = ω y := by dsimp only [f]; rw [dite_eq_right hy]
      rw [hxy, hwy] at hmem
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hmem
      have hz' := congrArg Fin.val (ω.injective hz)
      dsimp at hz'; omega
    · have hmem : f y ∈ P := by
        dsimp only [f]; rw [dite_eq_left hy]; exact Finset.orderEmbOfFin_mem _ _ _
      have hwx : f x = ω x := by dsimp only [f]; rw [dite_eq_right hx]
      rw [← hxy, hwx] at hmem
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hmem
      have hz' := congrArg Fin.val (ω.injective hz)
      dsimp at hz'; omega
    · dsimp only [f] at hxy
      rw [dite_eq_right hx, dite_eq_right hy] at hxy
      exact ω.injective hxy
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private theorem replacePrefix_lt {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n))
    (newPref : Equiv.Perm (Fin L)) {x : Fin n} (hx : x.val < L) :
    replacePrefix hLn ω newPref x =
      (prefixValSet hLn ω).orderEmbOfFin (card_prefixValSet hLn ω) (newPref ⟨x.val, hx⟩) := by
  change (if h : x.val < L then _ else _) = _
  rw [dite_eq_left hx]

private theorem replacePrefix_ge {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n))
    (newPref : Equiv.Perm (Fin L)) {x : Fin n} (hx : L ≤ x.val) :
    replacePrefix hLn ω newPref x = ω x := by
  change (if h : x.val < L then _ else _) = _
  rw [dite_eq_right (not_lt.mpr hx)]

private theorem replacePrefix_extractPrefix {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n)) :
    replacePrefix hLn ω (extractPrefix hLn ω) = ω := by
  apply Equiv.ext
  intro x
  by_cases hx : x.val < L
  · rw [replacePrefix_lt hLn ω (extractPrefix hLn ω) hx, ← Finset.coe_orderIsoOfFin_apply]
    change ((prefixValSet hLn ω).orderIsoOfFin (card_prefixValSet hLn ω)
      (extractPrefix hLn ω ⟨x.val, hx⟩)).1 = ω x
    dsimp only [extractPrefix]
    rw [Equiv.trans_apply, Equiv.ofBijective_apply]
    change (((prefixValSet hLn ω).orderIsoOfFin (card_prefixValSet hLn ω)).toEquiv
      (((prefixValSet hLn ω).orderIsoOfFin (card_prefixValSet hLn ω)).toEquiv.symm _)).1 = ω x
    rw [Equiv.apply_symm_apply]
  · rw [replacePrefix_ge hLn ω (extractPrefix hLn ω) (not_lt.mp hx)]

private theorem prefixValSet_replacePrefix {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n))
    (newPref : Equiv.Perm (Fin L)) :
    prefixValSet hLn (replacePrefix hLn ω newPref) = prefixValSet hLn ω := by
  refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    rw [replacePrefix_lt hLn ω newPref (x := ⟨x.val, lt_of_lt_of_le x.isLt hLn⟩) x.isLt]
    exact Finset.orderEmbOfFin_mem _ _ _
  · rw [card_prefixValSet, card_prefixValSet]

private theorem extractPrefix_replacePrefix {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n))
    (newPref : Equiv.Perm (Fin L)) :
    extractPrefix hLn (replacePrefix hLn ω newPref) = newPref := by
  let ω' := replacePrefix hLn ω newPref
  let P := prefixValSet hLn ω
  let hP := card_prefixValSet hLn ω
  let P' := prefixValSet hLn ω'
  let hP' := card_prefixValSet hLn ω'
  have hP_eq : P' = P := prefixValSet_replacePrefix hLn ω newPref
  have hemb : P'.orderEmbOfFin hP' = P.orderEmbOfFin hP :=
    (Finset.orderEmbOfFin_unique' hP' (f := P.orderEmbOfFin hP)
      (fun a ↦ hP_eq.symm.subset (Finset.orderEmbOfFin_mem P hP a))).symm
  apply Equiv.ext
  intro x
  apply (P.orderEmbOfFin hP).injective
  have h1 : P'.orderEmbOfFin hP' (extractPrefix hLn ω' x) =
      ω' ⟨x.val, lt_of_lt_of_le x.isLt hLn⟩ := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    dsimp only [extractPrefix]
    rw [Equiv.trans_apply, Equiv.ofBijective_apply]
    change ((P'.orderIsoOfFin hP').toEquiv ((P'.orderIsoOfFin hP').toEquiv.symm _)).1 = _
    rw [Equiv.apply_symm_apply]
  rw [hemb] at h1
  rw [h1]
  exact (replacePrefix_lt hLn ω newPref (x := ⟨x.val, lt_of_lt_of_le x.isLt hLn⟩) x.isLt).trans
    (congrArg (P.orderEmbOfFin hP) (congrArg newPref (Fin.ext rfl)))

private theorem replacePrefix_replacePrefix {n L : ℕ} (hLn : L ≤ n) (ω : Equiv.Perm (Fin n))
    (p₁ p₂ : Equiv.Perm (Fin L)) :
    replacePrefix hLn (replacePrefix hLn ω p₁) p₂ = replacePrefix hLn ω p₂ := by
  apply Equiv.ext
  intro x
  by_cases hx : x.val < L
  · rw [replacePrefix_lt hLn _ p₂ hx, replacePrefix_lt hLn ω p₂ hx]
    let P := prefixValSet hLn ω
    let hP := card_prefixValSet hLn ω
    let P' := prefixValSet hLn (replacePrefix hLn ω p₁)
    let hP' := card_prefixValSet hLn (replacePrefix hLn ω p₁)
    have hP_eq : P' = P := prefixValSet_replacePrefix hLn ω p₁
    have hemb : P'.orderEmbOfFin hP' = P.orderEmbOfFin hP :=
      (Finset.orderEmbOfFin_unique' hP' (f := P.orderEmbOfFin hP)
        (fun a ↦ hP_eq.symm.subset (Finset.orderEmbOfFin_mem P hP a))).symm
    exact congrArg (fun emb : Fin L ↪o Fin n ↦ emb (p₂ ⟨x.val, hx⟩)) hemb
  · rw [replacePrefix_ge hLn _ p₂ (not_lt.mp hx),
      replacePrefix_ge hLn ω p₁ (not_lt.mp hx),
      replacePrefix_ge hLn ω p₂ (not_lt.mp hx)]

private theorem extractPrefix_mem_avoids {n : ℕ} {ω : Equiv.Perm (Fin n)}
    {q : PatternPerm} (hq : q.perm ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ =
      ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩)
    (hω : ω ∈ avoidsSet n (appendLastBelowSet q : Set PatternPerm))
    (hD : ω.descentSet.Nonempty) :
    let i := ω.descentSet.max' hD
    have hi_lt : i.val + 1 < n :=
      ((Equiv.Perm.isDescentAt_iff _ _).mp
        ((Equiv.Perm.mem_descentSet_iff _ _).mp (ω.descentSet.max'_mem hD))).1
    extractPrefix (by omega : i.val + 1 ≤ n) ω ∈ Equiv.Perm.avoidsFinset (i.val + 1) q := by
  intro i hi_lt
  have hdesc : ω ⟨i.val + 1, hi_lt⟩ < ω i :=
    ((Equiv.Perm.isDescentAt_iff _ _).mp
      ((Equiv.Perm.mem_descentSet_iff _ _).mp (ω.descentSet.max'_mem hD))).2
  rw [Equiv.Perm.mem_avoidsFinset, Equiv.Perm.avoidsPattern_iff,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  rintro ⟨e, he_iso⟩
  let L := i.val + 1
  have hLn : L ≤ n := by omega
  let e0 : Fin q.size ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun r ↦ ⟨(e r).val, lt_of_lt_of_le (e r).isLt hLn⟩)
      fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (e.strictMono hab))
  have he0_iso : IsOrderIsomorphic (fun r ↦ ω (e0 r)) q.perm := by
    rw [isOrderIsomorphic_def] at he_iso ⊢
    intro a b
    have h1 : extractPrefix hLn ω (e a) < extractPrefix hLn ω (e b) ↔
        ω (e0 a) < ω (e0 b) := by
      let P := prefixValSet hLn ω
      let hP := card_prefixValSet hLn ω
      have heva : (P.orderIsoOfFin hP (extractPrefix hLn ω (e a))).1 = ω (e0 a) := by
        dsimp only [extractPrefix]
        rw [Equiv.trans_apply, Equiv.ofBijective_apply]
        change ((P.orderIsoOfFin hP).toEquiv ((P.orderIsoOfFin hP).toEquiv.symm _)).1 = _
        rw [Equiv.apply_symm_apply]
        rfl
      have hevb : (P.orderIsoOfFin hP (extractPrefix hLn ω (e b))).1 = ω (e0 b) := by
        dsimp only [extractPrefix]
        rw [Equiv.trans_apply, Equiv.ofBijective_apply]
        change ((P.orderIsoOfFin hP).toEquiv ((P.orderIsoOfFin hP).toEquiv.symm _)).1 = _
        rw [Equiv.apply_symm_apply]
        rfl
      have hord : extractPrefix hLn ω (e a) < extractPrefix hLn ω (e b) ↔
          (P.orderIsoOfFin hP (extractPrefix hLn ω (e a))).1 <
            (P.orderIsoOfFin hP (extractPrefix hLn ω (e b))).1 :=
        ((P.orderIsoOfFin hP).lt_iff_lt).symm
      rw [heva, hevb] at hord
      exact hord
    exact h1.symm.trans (he_iso a b)
  let lastIdx : Fin q.size := ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩
  have hle_i : e0 lastIdx ≤ i := by
    have hlt : (e lastIdx).val < i.val + 1 := (e lastIdx).isLt
    exact Fin.le_def.mpr (by dsimp [e0]; exact Nat.le_of_lt_succ hlt)
  let j : Fin n := ⟨i.val + 1, hi_lt⟩
  have hij : i < j := Fin.lt_def.mpr (by dsimp [j]; omega)
  have h_all_lt : ∀ r : Fin q.size, ω (e0 r) < ω j := by
    intro r
    exact ((avoidsSet_appendLastBelowSet_iff ω q).mp hω) e0 he0_iso j
      (hle_i.trans_lt hij) r
  rcases eq_or_lt_of_le hle_i with he_eq | he_lt
  · have h1 := h_all_lt lastIdx
    rw [he_eq] at h1
    exact hdesc.asymm h1
  · let e1fun : Fin q.size → Fin n := fun r ↦ if r = lastIdx then i else e0 r
    have he1_sm : StrictMono e1fun := fun a b hab ↦ by
      dsimp only [e1fun]
      split_ifs with ha hb hb
      · subst ha hb; exact absurd hab (lt_irrefl _)
      · have hle : b ≤ lastIdx := Fin.le_def.mpr (Nat.le_sub_one_of_lt b.isLt)
        exact absurd (hab.trans_le hle) (by subst ha; exact lt_irrefl _)
      · subst hb
        exact (e0.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt a.isLt))).trans_lt he_lt
      · exact e0.strictMono hab
    let e1 : Fin q.size ↪o Fin n := OrderEmbedding.ofStrictMono e1fun he1_sm
    have he1_iso : IsOrderIsomorphic (fun r ↦ ω (e1 r)) q.perm := by
      rw [isOrderIsomorphic_def] at he0_iso ⊢
      intro a b
      change ω (e1fun a) < ω (e1fun b) ↔ q.perm a < q.perm b
      dsimp only [e1fun]
      have hmax : ∀ r : Fin q.size, r ≠ lastIdx → q.perm r < q.perm lastIdx := fun r hr ↦ by
        rw [hq]
        have hne : q.perm r ≠ ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ := fun h ↦
          hr (q.perm.injective (h.trans hq.symm))
        exact lt_of_le_of_ne (Fin.le_def.mpr (Nat.le_sub_one_of_lt (q.perm r).isLt))
          (by simpa [lastIdx] using hne)
      split_ifs with ha hb hb
      · subst ha hb; simp
      · subst ha
        refine ⟨fun h ↦ absurd (lt_trans (h_all_lt b) hdesc) h.not_gt, fun h ↦ ?_⟩
        exact absurd (hmax b hb) h.not_gt
      · subst hb
        have hlt_w : ω (e0 a) < ω i := (h_all_lt a).trans hdesc
        exact ⟨fun _ ↦ hmax a ha, fun _ ↦ hlt_w⟩
      · exact he0_iso a b
    have hij' : e1 lastIdx < j := by dsimp [e1, e1fun]; simpa using hij
    have h1 := ((avoidsSet_appendLastBelowSet_iff ω q).mp hω) e1 he1_iso j hij' lastIdx
    have h1' : ω i < ω j := by simpa [e1, e1fun] using h1
    exact hdesc.asymm h1'

private theorem replacePrefix_mem_avoids_and_descentSet {n : ℕ} {ω : Equiv.Perm (Fin n)}
    {q : PatternPerm} (hq : q.perm ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ =
      ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩)
    (hD : ω.descentSet.Nonempty)
    (newPref : Equiv.Perm (Fin ((ω.descentSet.max' hD).val + 1)))
    (hnew : newPref ∈ Equiv.Perm.avoidsFinset ((ω.descentSet.max' hD).val + 1) q)
    (hfix : newPref (Fin.last (ω.descentSet.max' hD).val) =
      extractPrefix
        (by
          have := ((Equiv.Perm.isDescentAt_iff _ _).mp
            ((Equiv.Perm.mem_descentSet_iff _ _).mp (ω.descentSet.max'_mem hD))).1
          omega)
        ω (Fin.last (ω.descentSet.max' hD).val)) :
    let i := ω.descentSet.max' hD
    have hi_lt : i.val + 1 < n :=
      ((Equiv.Perm.isDescentAt_iff _ _).mp
        ((Equiv.Perm.mem_descentSet_iff _ _).mp (ω.descentSet.max'_mem hD))).1
    let ω' := replacePrefix (by omega : i.val + 1 ≤ n) ω newPref
    ω' ∈ avoidsSet n (appendLastBelowSet q : Set PatternPerm) ∧
      ∃ hD' : ω'.descentSet.Nonempty, ω'.descentSet.max' hD' = i := by
  intro i hi_lt ω'
  let L := i.val + 1
  have hLn : L ≤ n := by omega
  have hdesc : ω ⟨L, hi_lt⟩ < ω i :=
    ((Equiv.Perm.isDescentAt_iff _ _).mp
      ((Equiv.Perm.mem_descentSet_iff _ _).mp (ω.descentSet.max'_mem hD))).2
  have hω'_i : ω' i = ω i := by
    have h1 := replacePrefix_lt hLn ω newPref (show i.val < L by dsimp [L]; omega)
    have h2 : (⟨i.val, show i.val < L by dsimp [L]; omega⟩ : Fin L) = Fin.last i.val := rfl
    rw [h1, h2, hfix]
    have heq := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ i) (replacePrefix_extractPrefix hLn ω)
    rw [replacePrefix_lt hLn ω (extractPrefix hLn ω) (show i.val < L by dsimp [L]; omega)] at heq
    exact heq
  have hω'_ge : ∀ x : Fin n, L ≤ x.val → ω' x = ω x := fun x hx ↦
    replacePrefix_ge hLn ω newPref hx
  have hdesc' : ω' ⟨L, hi_lt⟩ < ω' i := by
    rw [hω'_i, hω'_ge ⟨L, hi_lt⟩ le_rfl]
    exact hdesc
  have hi_mem : i ∈ ω'.descentSet :=
    (Equiv.Perm.mem_descentSet_iff _ _).mpr ((Equiv.Perm.isDescentAt_iff _ _).mpr ⟨hi_lt, hdesc'⟩)
  have hD' : ω'.descentSet.Nonempty := ⟨i, hi_mem⟩
  have hmax' : ω'.descentSet.max' hD' = i := by
    refine le_antisymm ?_ (Finset.le_max' _ i hi_mem)
    refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨hx_lt, hxd⟩ :=
      (Equiv.Perm.isDescentAt_iff _ _).mp ((Equiv.Perm.mem_descentSet_iff _ _).mp hx)
    have hge1 : L ≤ x.val := by dsimp [L]; have := Fin.lt_def.mp hlt; omega
    have hge2 : L ≤ (⟨x.val + 1, hx_lt⟩ : Fin n).val := by dsimp; omega
    rw [hω'_ge x hge1, hω'_ge ⟨x.val + 1, hx_lt⟩ hge2] at hxd
    have hx_mem : x ∈ ω.descentSet :=
      (Equiv.Perm.mem_descentSet_iff _ _).mpr ((Equiv.Perm.isDescentAt_iff _ _).mpr ⟨hx_lt, hxd⟩)
    exact hlt.not_ge (Finset.le_max' _ x hx_mem)
  refine ⟨?_, hD', hmax'⟩
  rw [avoidsSet_appendLastBelowSet_iff]
  intro e he_iso j hj r
  let lastIdx : Fin q.size := ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩
  by_cases hle : (e lastIdx).val < L
  · exfalso
    have h_all_lt : ∀ t : Fin q.size, (e t).val < L := fun t ↦ by
      have h1 := e.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt t.isLt) : t ≤ lastIdx)
      exact lt_of_le_of_lt (Fin.le_def.mp h1) hle
    let e' : Fin q.size ↪o Fin L :=
      OrderEmbedding.ofStrictMono (fun t ↦ ⟨(e t).val, h_all_lt t⟩)
        fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (e.strictMono hab))
    have hcont : newPref.ContainsPattern q := by
      rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      refine ⟨e', ?_⟩
      rw [isOrderIsomorphic_def] at he_iso ⊢
      intro a b
      have ha : ω' (e a) = (prefixValSet hLn ω).orderEmbOfFin (card_prefixValSet hLn ω)
          (newPref (e' a)) :=
        replacePrefix_lt hLn ω newPref (h_all_lt a)
      have hb : ω' (e b) = (prefixValSet hLn ω).orderEmbOfFin (card_prefixValSet hLn ω)
          (newPref (e' b)) :=
        replacePrefix_lt hLn ω newPref (h_all_lt b)
      have heq_lt : newPref (e' a) < newPref (e' b) ↔ ω' (e a) < ω' (e b) := by
        rw [ha, hb, OrderEmbedding.lt_iff_lt]
      exact heq_lt.trans (he_iso a b)
    exact absurd hcont ((Equiv.Perm.avoidsPattern_iff _ _).mp
      (Equiv.Perm.mem_avoidsFinset.mp hnew))
  · have hge_last : L ≤ (e lastIdx).val := not_lt.mp hle
    have hge_j : L ≤ j.val := le_trans hge_last (Nat.le_of_lt (Fin.lt_def.mp hj))
    have hi_e : i < e lastIdx := Fin.lt_def.mpr (by dsimp [L] at hge_last; omega)
    have h_last_j : ω' (e lastIdx) < ω' j := by
      rw [hω'_ge (e lastIdx) hge_last, hω'_ge j hge_j]
      exact strictMono_tail_of_max_descentSet (hD := hD) (e lastIdx) j hi_e hj
    have hr_le : ω' (e r) ≤ ω' (e lastIdx) := by
      rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.isLt) : r ≤ lastIdx) with
        rfl | hr
      · exact le_rfl
      · have hq_lt : q.perm r < q.perm lastIdx := by
          rw [hq]
          have hne : q.perm r ≠ ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ := fun h ↦
            hr.ne (q.perm.injective (h.trans hq.symm))
          exact lt_of_le_of_ne (Fin.le_def.mpr (Nat.le_sub_one_of_lt (q.perm r).isLt))
            (by simpa [lastIdx] using hne)
        exact (((isOrderIsomorphic_def _ _).mp he_iso r lastIdx).mpr hq_lt).le
    exact lt_of_le_of_lt hr_le h_last_j

private noncomputable def mapRightDesc {n : ℕ} {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.perm ⟨q₁.size - 1, Nat.sub_lt q₁.size_pos one_pos⟩ =
      ⟨q₁.size - 1, Nat.sub_lt q₁.size_pos one_pos⟩)
    (G : ∀ L : ℕ, Equiv.Perm.avoidsFinset L q₁ ≃ Equiv.Perm.avoidsFinset L q₂)
    (ω : Equiv.Perm (Fin n))
    (hω : ω ∈ avoidsSet n (appendLastBelowSet q₁ : Set PatternPerm)) :
    Equiv.Perm (Fin n) :=
  @dite _ ω.descentSet.Nonempty (Classical.propDecidable _)
    (fun hD ↦
      let i := ω.descentSet.max' hD
      have hi_lt : i.val + 1 < n :=
        ((Equiv.Perm.isDescentAt_iff _ _).mp
          ((Equiv.Perm.mem_descentSet_iff _ _).mp (ω.descentSet.max'_mem hD))).1
      let L := i.val + 1
      let pref : Equiv.Perm.avoidsFinset L q₁ :=
        ⟨extractPrefix (by omega) ω, extractPrefix_mem_avoids hq₁ hω hD⟩
      replacePrefix (by omega) ω (G L pref).1)
    (fun _ ↦ ω)

private theorem replacePrefix_apply_symm_cancel {n L L' : ℕ} (hLL : L = L')
    (hLn : L ≤ n) (hLn' : L' ≤ n) (ω ω' : Equiv.Perm (Fin n))
    {q₁ q₂ : PatternPerm}
    (G : ∀ m : ℕ, Equiv.Perm.avoidsFinset m q₁ ≃ Equiv.Perm.avoidsFinset m q₂)
    (pref : Equiv.Perm.avoidsFinset L q₁) (hpref : pref.1 = extractPrefix hLn ω)
    (hω' : ω' = replacePrefix hLn ω (G L pref).1)
    (hmem : extractPrefix hLn' ω' ∈ Equiv.Perm.avoidsFinset L' q₂) :
    replacePrefix hLn' ω' ((G L').symm ⟨extractPrefix hLn' ω', hmem⟩).1 = ω := by
  subst hLL
  subst hω'
  have hex : extractPrefix hLn (replacePrefix hLn ω (G L pref).1) = (G L pref).1 :=
    extractPrefix_replacePrefix hLn ω (G L pref).1
  have hsub : (⟨extractPrefix hLn (replacePrefix hLn ω (G L pref).1), hmem⟩ :
      Equiv.Perm.avoidsFinset L q₂) = G L pref := Subtype.ext hex
  rw [hsub, Equiv.symm_apply_apply, replacePrefix_replacePrefix, hpref,
    replacePrefix_extractPrefix]

private theorem mapRightDesc_invol {n : ℕ} {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.perm ⟨q₁.size - 1, Nat.sub_lt q₁.size_pos one_pos⟩ =
      ⟨q₁.size - 1, Nat.sub_lt q₁.size_pos one_pos⟩)
    (hq₂ : q₂.perm ⟨q₂.size - 1, Nat.sub_lt q₂.size_pos one_pos⟩ =
      ⟨q₂.size - 1, Nat.sub_lt q₂.size_pos one_pos⟩)
    (G : ∀ L : ℕ, Equiv.Perm.avoidsFinset L q₁ ≃ Equiv.Perm.avoidsFinset L q₂)
    (hG_last : ∀ (L : ℕ) (hL : 0 < L) (p : Equiv.Perm.avoidsFinset L q₁),
      (G L p).1 ⟨L - 1, Nat.sub_lt hL one_pos⟩ = p.1 ⟨L - 1, Nat.sub_lt hL one_pos⟩)
    (ω : Equiv.Perm (Fin n))
    (hω : ω ∈ avoidsSet n (appendLastBelowSet q₁ : Set PatternPerm))
    (hω_out : mapRightDesc hq₁ G ω hω ∈
      avoidsSet n (appendLastBelowSet q₂ : Set PatternPerm)) :
    mapRightDesc hq₂ (fun L ↦ (G L).symm) (mapRightDesc hq₁ G ω hω) hω_out = ω := by
  set ω' := mapRightDesc hq₁ G ω hω
  change @dite _ ω'.descentSet.Nonempty (Classical.propDecidable _) _ _ = ω
  by_cases hD : ω.descentSet.Nonempty
  · set i := ω.descentSet.max' hD
    have hi_lt : i.val + 1 < n :=
      ((Equiv.Perm.isDescentAt_iff _ _).mp
        ((Equiv.Perm.mem_descentSet_iff _ _).mp (ω.descentSet.max'_mem hD))).1
    set L := i.val + 1
    have hLn : L ≤ n := by omega
    set pref : Equiv.Perm.avoidsFinset L q₁ :=
      ⟨extractPrefix hLn ω, extractPrefix_mem_avoids hq₁ hω hD⟩
    have hω'_eq : ω' = replacePrefix hLn ω (G L pref).1 := by
      change @dite _ ω.descentSet.Nonempty (Classical.propDecidable _) _ _ = _
      rw [dite_eq_left hD]
    have hprop := replacePrefix_mem_avoids_and_descentSet hq₂ hD (G L pref).1
      (G L pref).2 (hG_last L (Nat.succ_pos _) pref)
    obtain ⟨_, hD'_rep, hmax'_rep⟩ := hprop
    have hD' : ω'.descentSet.Nonempty := by rw [hω'_eq]; exact hD'_rep
    have hmax' : ω'.descentSet.max' hD' = i := by
      have h1 : (replacePrefix hLn ω (G L pref).1).descentSet.max' hD'_rep = i := hmax'_rep
      simpa only [← hω'_eq] using h1
    rw [dite_eq_left hD']
    set i' := ω'.descentSet.max' hD'
    have hi'_lt : i'.val + 1 < n :=
      ((Equiv.Perm.isDescentAt_iff _ _).mp
        ((Equiv.Perm.mem_descentSet_iff _ _).mp (ω'.descentSet.max'_mem hD'))).1
    set L' := i'.val + 1
    have hLn' : L' ≤ n := by omega
    have hLL : L = L' := congrArg (fun x : Fin n ↦ x.val + 1) hmax'.symm
    exact replacePrefix_apply_symm_cancel hLL hLn hLn' ω ω' G pref rfl hω'_eq _
  · have hω'_eq : ω' = ω := by
      change @dite _ ω.descentSet.Nonempty (Classical.propDecidable _) _ _ = _
      rw [dite_eq_right hD]
    have hD' : ¬ ω'.descentSet.Nonempty := by rw [hω'_eq]; exact hD
    rw [dite_eq_right hD']
    exact hω'_eq

/-- Lifting theorem (Section 5, lines 366-368, and Section 4): if a family of bijections
`Av_L(12...(k-1)) ≃ Av_L(m(m-1)...21(m+1)...(k-1))` fixes all right-to-left maxima, then
`A_{k,k}` and `A_{k,k,m}` are Wilf-equivalent. -/
theorem isSetWilfEquivalent_patternA_patternAm_of_existsRToLMaxBijection
    {k m : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hmk : m < k - 1)
    (hG : ExistsRToLMaxBijection (k - 1) m (by omega) hm hmk.le) :
    IsSetWilfEquivalent (patternA k (by omega)) (patternAm k m hm hmk) := by
  rw [existsRToLMaxBijection_def] at hG
  choose G hG_rtl using hG
  let q₁ := PatternPerm.increasingPerm (k - 1) (by omega)
  let q₂ := patternRevPrefix (k - 1) m hm hmk.le
  have hq₁ : q₁.perm ⟨q₁.size - 1, Nat.sub_lt q₁.size_pos one_pos⟩ =
      ⟨q₁.size - 1, Nat.sub_lt q₁.size_pos one_pos⟩ := by
    dsimp [q₁]; rfl
  have hq₂ : q₂.perm ⟨q₂.size - 1, Nat.sub_lt q₂.size_pos one_pos⟩ =
      ⟨q₂.size - 1, Nat.sub_lt q₂.size_pos one_pos⟩ :=
    perm_patternRevPrefix_last hm hmk
  have hG_last : ∀ (L : ℕ) (hL : 0 < L) (p : Equiv.Perm.avoidsFinset L q₁),
      (G L p).1 ⟨L - 1, Nat.sub_lt hL one_pos⟩ = p.1 ⟨L - 1, Nat.sub_lt hL one_pos⟩ :=
    fun L hL p ↦ (hG_rtl L p ⟨L - 1, Nat.sub_lt hL one_pos⟩).2
      ((Equiv.Perm.mem_rmaxSet_iff p.1 _).mp (p.1.pred_mem_rmaxSet (Nat.sub_lt hL one_pos)))
  have hGsymm_last : ∀ (L : ℕ) (hL : 0 < L) (w : Equiv.Perm.avoidsFinset L q₂),
      ((G L).symm w).1 ⟨L - 1, Nat.sub_lt hL one_pos⟩ = w.1 ⟨L - 1, Nat.sub_lt hL one_pos⟩ := by
    intro L hL w
    have h := hG_last L hL ((G L).symm w)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  refine isSetWilfEquivalent_of_equiv fun n ↦ ?_
  let toFun :
      {ω : Equiv.Perm (Fin n) //
        ω ∈ avoidsSet n (patternA k (by omega) : Set PatternPerm)} →
      {ω : Equiv.Perm (Fin n) //
        ω ∈ avoidsSet n (patternAm k m hm hmk : Set PatternPerm)} := fun ⟨ω, hω⟩ ↦ by
    have hω' : ω ∈ avoidsSet n (appendLastBelowSet q₁ : Set PatternPerm) := by
      simpa only [patternA_def] using hω
    refine ⟨mapRightDesc hq₁ G ω hω', ?_⟩
    rw [patternAm_def]
    by_cases hD : ω.descentSet.Nonempty
    · change @dite _ ω.descentSet.Nonempty (Classical.propDecidable _) _ _ ∈ _
      rw [dite_eq_left hD]
      exact (replacePrefix_mem_avoids_and_descentSet hq₂ hD _
        (G _ _).2 (hG_last _ (Nat.succ_pos _) _)).1
    · change @dite _ ω.descentSet.Nonempty (Classical.propDecidable _) _ _ ∈ _
      rw [dite_eq_right hD]
      exact mem_avoidsSet_appendLastBelow_of_strictMono
        (strictMono_of_descentSet_eq_empty hD) q₂
  let invFun :
      {ω : Equiv.Perm (Fin n) //
        ω ∈ avoidsSet n (patternAm k m hm hmk : Set PatternPerm)} →
      {ω : Equiv.Perm (Fin n) //
        ω ∈ avoidsSet n (patternA k (by omega) : Set PatternPerm)} := fun ⟨ω, hω⟩ ↦ by
    have hω' : ω ∈ avoidsSet n (appendLastBelowSet q₂ : Set PatternPerm) := by
      simpa only [patternAm_def] using hω
    refine ⟨mapRightDesc hq₂ (fun L ↦ (G L).symm) ω hω', ?_⟩
    rw [patternA_def]
    by_cases hD : ω.descentSet.Nonempty
    · change @dite _ ω.descentSet.Nonempty (Classical.propDecidable _) _ _ ∈ _
      rw [dite_eq_left hD]
      exact (replacePrefix_mem_avoids_and_descentSet hq₁ hD _
        ((G _).symm _).2 (hGsymm_last _ (Nat.succ_pos _) _)).1
    · change @dite _ ω.descentSet.Nonempty (Classical.propDecidable _) _ _ ∈ _
      rw [dite_eq_right hD]
      exact mem_avoidsSet_appendLastBelow_of_strictMono
        (strictMono_of_descentSet_eq_empty hD) q₁
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨ω, hω⟩
    apply Subtype.ext
    have hω' : ω ∈ avoidsSet n (appendLastBelowSet q₁ : Set PatternPerm) := by
      simpa only [patternA_def] using hω
    have h_out : mapRightDesc hq₁ G ω hω' ∈
        avoidsSet n (appendLastBelowSet q₂ : Set PatternPerm) := by
      simpa only [patternAm_def] using (toFun ⟨ω, hω⟩).2
    change mapRightDesc hq₂ (fun L ↦ (G L).symm) (mapRightDesc hq₁ G ω hω') h_out = ω
    exact mapRightDesc_invol hq₁ hq₂ G hG_last ω hω' h_out
  · rintro ⟨ω, hω⟩
    apply Subtype.ext
    have hω' : ω ∈ avoidsSet n (appendLastBelowSet q₂ : Set PatternPerm) := by
      simpa only [patternAm_def] using hω
    have h_out : mapRightDesc hq₂ (fun L ↦ (G L).symm) ω hω' ∈
        avoidsSet n (appendLastBelowSet q₁ : Set PatternPerm) := by
      simpa only [patternA_def] using (invFun ⟨ω, hω⟩).2
    change mapRightDesc hq₁ G (mapRightDesc hq₂ (fun L ↦ (G L).symm) ω hω') h_out = ω
    have h_eq := mapRightDesc_invol hq₂ hq₁ (fun L ↦ (G L).symm) hGsymm_last ω hω' h_out
    have hGss : (fun L ↦ ((G L).symm).symm) = G := funext fun L ↦ Equiv.symm_symm (G L)
    rwa [hGss] at h_eq

end RightmostDescent

/-! ### Sections 4 & 5 Main Theorems -/

section MainTheorems

/-- **Theorem (`\label{thebees}`, Wilf-equivalence part)** (`k ≥ 4`): `Av(A_{k,k})` and
`Av(B_{k,k})` are Wilf-equivalent. -/
theorem thebees_wilf {k : ℕ} (hk : 4 ≤ k) :
    IsSetWilfEquivalent (patternA k (by omega)) (patternB k (by omega)) := by
  rw [patternB_eq_patternAm_two k hk]
  refine isSetWilfEquivalent_patternA_patternAm_of_existsRToLMaxBijection
    hk (by decide) (by omega) ?_
  rw [existsRToLMaxBijection_def]
  intro n
  obtain ⟨g, hg⟩ := fixing_lemma n (k - 1) (by omega)
  have hpat := patternRevPrefix_two_eq_pattern213Tail (k - 1) (by omega)
  let e : Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm (k - 1) (by omega)) ≃
      Equiv.Perm.avoidsFinset n (patternRevPrefix (k - 1) 2 (by decide) (by omega)) :=
    { toFun := fun p ↦ ⟨(g p).1, hpat.symm ▸ (g p).2⟩
      invFun := fun w ↦ g.symm ⟨w.1, hpat ▸ w.2⟩
      left_inv := fun p ↦ Subtype.ext (congrArg Subtype.val (g.symm_apply_apply p))
      right_inv := fun w ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val (g.apply_symm_apply ⟨w.1, hpat ▸ w.2⟩)) }
  refine ⟨e, fun p i ↦ ?_⟩
  obtain ⟨hco, hval⟩ := hg p 1 (by omega) i
  rw [isRightToLeftMaxAt_iff_coRank_eq_one, isRightToLeftMaxAt_iff_coRank_eq_one]
  exact ⟨hco.symm, fun h ↦ hval h⟩

/-- **Theorem (`\label{thebees}`, non-algebraicity part)** (odd `k ≥ 5`): `A_{B_{k,k}}(z)` is not
algebraic over `ℂ[X]`. -/
theorem thebees_nonalg {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) :
    ¬ IsAlgebraic ℂ[X] (avSeries ℂ (patternB k (by omega))) := by
  rw [← avSeries_eq_of_isSetWilfEquivalent ℂ (thebees_wilf (by omega : 4 ≤ k))]
  exact odd_gt_three_nonalg (by omega) hodd

/-- **Theorem (`\label{thebees}`)** (combined statement): for all `k ≥ 4`, `Av(A_{k,k})` and
`Av(B_{k,k})` are Wilf-equivalent, and for all odd `k ≥ 5`, `A_{B_{k,k}}(z)` is not algebraic. -/
theorem thebees_theorem :
    (∀ (k : ℕ) (hk : 4 ≤ k),
      IsSetWilfEquivalent (patternA k (by omega)) (patternB k (by omega))) ∧
    (∀ (k : ℕ) (hk : 5 ≤ k), Odd k →
      ¬ IsAlgebraic ℂ[X] (avSeries ℂ (patternB k (by omega)))) :=
  ⟨fun _ hk ↦ thebees_wilf hk, fun _ hk hodd ↦ thebees_nonalg hk hodd⟩

/-- **Theorem (`\label{west-backelin}`)** (`2 ≤ m ≤ k - 1`): for all `n : ℕ`,
`|Av_n(12...k)| = |Av_n(m(m-1)...21(m+1)...k)|`. -/
theorem west_backelin_theorem {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k - 1) (n : ℕ) :
    (Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm k (by omega))).card =
      (Equiv.Perm.avoidsFinset n (patternRevPrefix k m (by omega) (by omega))).card := by
  let σ₁ := PatternPerm.increasingPerm m (by omega)
  let σ₂ := PatternPerm.decreasingPerm m (by omega)
  let τ := PatternPerm.increasingPerm (k - m) (by omega)
  have h1 : PatternPerm.increasingPerm k (by omega) = σ₁.directSum τ := by
    apply PatternPerm.eq_of_size_eq (by simp [σ₁, τ]; omega)
    intro i
    have hL : ((PatternPerm.increasingPerm k (by omega)).perm i).val = i.val := by
      rw [PatternPerm.perm_increasingPerm]; rfl
    let j : Fin (σ₁.directSum τ).size := i.cast (by simp [σ₁, τ]; omega)
    have hR := PatternPerm.val_perm_directSum σ₁ τ j
    have hj : j.val = i.val := rfl
    rw [hL, hR]
    have hsz₁ : σ₁.size = m := PatternPerm.size_increasingPerm m (by omega)
    by_cases hlt : j.val < σ₁.size
    · rw [dite_eq_left hlt, PatternPerm.perm_increasingPerm]; exact hj.symm
    · rw [dite_eq_right hlt, PatternPerm.perm_increasingPerm]
      change i.val = σ₁.size + (j.val - σ₁.size)
      rw [hsz₁] at hlt ⊢
      omega
  have h2 : patternRevPrefix k m (by omega) (by omega) = σ₂.directSum τ := by
    change (if h : m = k then _ else _) = σ₂.directSum τ
    exact dite_eq_right (by omega : m ≠ k)
  rw [h1, h2]
  exact Equiv.Perm.card_avoidsFinset_directSum_inc_eq_dec m (by omega) τ n

/-- **Section 5 conditional theorem (lines 366-368)**: if Question `\label{bijective}` has an
affirmative answer for `(k - 1, m)` with `k > 3` odd and `1 < m < k - 1`, then `A_{A_{k,k,m}}(z)`
is not algebraic over `ℂ[X]`. -/
theorem patternAm_nonalg_of_existsRToLMaxBijection {k m : ℕ} (hk : 3 < k) (hodd : Odd k)
    (hm : 1 < m) (hmk : m < k - 1)
    (hG : ExistsRToLMaxBijection (k - 1) m (by omega) (by omega) hmk.le) :
    ¬ IsAlgebraic ℂ[X] (avSeries ℂ (patternAm k m (by omega) hmk)) := by
  have hwilf := isSetWilfEquivalent_patternA_patternAm_of_existsRToLMaxBijection
    (by omega : 4 ≤ k) (by omega : 1 ≤ m) hmk hG
  rw [← avSeries_eq_of_isSetWilfEquivalent ℂ hwilf]
  exact odd_gt_three_nonalg hk hodd

end MainTheorems

end Papers.arxiv_2310_13649
