module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.LenstraLinAlg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derived Rational Linear Algebra Operations and Extended-Euclidean Unimodular Completion

This module proves the exact specifications of `ratDet`, `ratSolve`, `ratInv`, and `ratNullVec`
built atop `LenstraLinAlg`'s no-swap Gauss-Jordan elimination, and provides the extended-Euclidean
unimodular matrix completion `euclidUnimodular` used in the affine-degenerate branch of Lenstra's
fixed-dimension ILP algorithm.
-/

namespace Papers.arxiv_2312_01804

public section

/-- Exactness of `listPermSign` relative to `Equiv.Perm.sign`: for any bijection
`σ : Equiv.Perm (Fin p)` encoded as a list `L` of length `p` with `L[a] = (σ a).val`,
`listPermSign L = (Equiv.Perm.sign σ : ℚ)`. -/
private lemma listPermSign_eq_perm_sign {p : ℕ} (σ : Equiv.Perm (Fin p)) (L : List ℕ)
    (hlen : L.length = p) (hL : ∀ a : Fin p, L.getD a.val 0 = (σ a).val) :
    listPermSign L = ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
  classical
  -- Count inversions of `σ` over `Fin p × Fin p`: `(-1)^invs = Equiv.Perm.sign σ`!
  -- Prove by induction on the number of inversions (or via `Equiv.Perm.sign_eq_prod_sub`, or
  -- swapping adjacent out-of-order elements — induction on `invs` is 25 lines and self-contained!).
  let invCount (τ : Equiv.Perm (Fin p)) : ℕ :=
    (Finset.univ.filter fun ab : Fin p × Fin p => ab.1 < ab.2 ∧ τ ab.2 < τ ab.1).card
  have hfold_eq : (List.range L.length).foldl (fun acc a =>
      acc + (List.range L.length).countP fun b =>
        decide (a < b) && decide (L.getD b 0 < L.getD a 0)) 0 = invCount σ := by
    have hsum : ∀ k ≤ p,
        (List.range k).foldl (fun acc a =>
          acc + (List.range p).countP fun b =>
            decide (a < b) && decide (L.getD b 0 < L.getD a 0)) 0 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin p => a.val < k),
          (Finset.univ.filter fun b : Fin p => a < b ∧ σ b < σ a).card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hflt : Finset.univ.filter (fun a : Fin p => a.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter fun a : Fin p => a.val < k) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hflt, Finset.sum_insert (by simp), add_comm]
        congr 1
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_bij
          (fun b hb => ⟨b, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1⟩)
          (fun b hb => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun b hb => ?_)
        · obtain ⟨hb_r, hb_p⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
          rw [List.mem_range] at hb_r
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb_p
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_p.1, ?_⟩
          have h1 := hL ⟨b, hb_r⟩
          have h2 := hL ⟨k, hk⟩
          exact Fin.lt_def.mpr (by rw [← h1, ← h2]; exact hb_p.2)
        · obtain ⟨_, hlt1, hlt2⟩ := Finset.mem_filter.mp hb
          refine ⟨b.val,
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt, ?_⟩), rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hlt1, by rw [hL b, hL ⟨k, hk⟩]; exact hlt2⟩
    have htotal := hsum p le_rfl
    rw [hlen]
    have huniv : Finset.univ.filter (fun a : Fin p => a.val < p) = Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact a.isLt
    rw [htotal, huniv]
    dsimp only [invCount]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1, x.2))
      (fun x hx => by
        obtain ⟨_, hx2⟩ := Finset.mem_sigma.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx2).2⟩)
      (fun x₁ _ x₂ _ h => by
        cases x₁; cases x₂; simp only [Prod.mk.injEq] at h
        rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl)
      (fun ab hab => ⟨⟨ab.1, ab.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩⟩, rfl⟩)
  -- Now prove `(-1 : ℤ) ^ invCount τ = Equiv.Perm.sign τ` by strong induction on `invCount τ`!
  have hsign_inv : ∀ (n : ℕ) (τ : Equiv.Perm (Fin p)), invCount τ = n →
      (if n % 2 = 0 then (1 : ℚ) else -1) = ((Equiv.Perm.sign τ : ℤ) : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro τ hn
      by_cases h0 : n = 0
      · subst h0
        have hτ1 : τ = 1 := by
          -- If `invCount τ = 0`, `τ` is strictly monotone on `Fin p`, hence `τ = id`!
          have hmono : StrictMono τ := by
            intro a b hab
            by_contra hnot
            have hlt : τ b < τ a := lt_of_le_of_ne (le_of_not_gt hnot)
              (fun h => ne_of_lt hab (τ.injective h.symm))
            have hmem : (a, b) ∈ Finset.univ.filter
                (fun ab : Fin p × Fin p => ab.1 < ab.2 ∧ τ ab.2 < τ ab.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt⟩
            have hpos : 0 < invCount τ := Finset.card_pos.mpr ⟨_, hmem⟩
            omega
          ext i
          -- Every strictly monotone bijection `Fin p → Fin p` is the identity!
          have hge_of : ∀ (f : Fin p → Fin p), StrictMono f →
              ∀ k : ℕ, ∀ hk : k < p, k ≤ (f ⟨k, hk⟩).val := by
            intro f hf k; induction k with
            | zero => intro _; omega
            | succ k ihk =>
              intro hk
              have hlt : (⟨k, by omega⟩ : Fin p) < ⟨k + 1, hk⟩ :=
                Fin.lt_def.mpr (Nat.lt_succ_self k)
              have hlt' := hf hlt
              have ihv := ihk (by omega)
              exact Nat.succ_le_of_lt (lt_of_le_of_lt ihv (Fin.lt_def.mp hlt'))
          have hmono_symm : StrictMono τ.symm := fun a b hab => by
            by_contra h
            have hle := hmono.monotone (le_of_not_gt h)
            simp only [Equiv.apply_symm_apply] at hle
            exact absurd hle (not_le_of_gt hab)
          have hle : (τ i).val ≤ i.val := by
            have := hge_of τ.symm hmono_symm (τ i).val (τ i).isLt
            simpa using this
          exact le_antisymm hle (hge_of τ hmono i.val i.isLt)
        subst hτ1; simp
      · -- Since `invCount τ > 0`, there exists an ADJACENT inversion `i` with `τ (i+1) < τ i`!
        have hex_adj : ∃ i : ℕ, ∃ hi : i + 1 < p,
            τ ⟨i + 1, hi⟩ < τ ⟨i, by omega⟩ := by
          by_contra hno
          push Not at hno
          have hmono : ∀ a b : Fin p, a < b → τ a < τ b := by
            intro a b hab
            have hle_chain : ∀ d : ℕ, ∀ h : a.val + d < p,
                τ a ≤ τ ⟨a.val + d, h⟩ := by
              intro d; induction d with
              | zero => intro _; exact le_rfl
              | succ d ihd =>
                intro h
                exact le_trans (ihd (by omega)) (hno (a.val + d) h)
            have hba : a.val < b.val := Fin.lt_def.mp hab
            have hle := hle_chain (b.val - a.val) (by omega)
            have hbe : (⟨a.val + (b.val - a.val), by omega⟩ : Fin p) = b := by
              apply Fin.ext; dsimp only; omega
            rw [hbe] at hle
            exact lt_of_le_of_ne hle (fun h => ne_of_lt hab (τ.injective h))
          have hcard0 : invCount τ = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ab _; rintro ⟨h1, h2⟩
            exact absurd h2 (not_lt.mpr (le_of_lt (hmono ab.1 ab.2 h1)))
          omega
        obtain ⟨i, hi, hadj⟩ := hex_adj
        let u : Fin p := ⟨i, by omega⟩
        let v : Fin p := ⟨i + 1, hi⟩
        have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
        let τ' := τ * Equiv.swap u v
        have hswap_lt : ∀ a b : Fin p, a < b → (a, b) ≠ (u, v) →
            Equiv.swap u v a < Equiv.swap u v b := by
          intro a b hab hne
          have habv : a.val < b.val := Fin.lt_def.mp hab
          have hne_pair : ¬ (a = u ∧ b = v) := fun h => hne (Prod.ext h.1 h.2)
          have hval : ∀ x : Fin p, (Equiv.swap u v x).val =
              if x = u then i + 1 else if x = v then i else x.val := by
            intro x
            by_cases hxu : x = u
            · subst hxu; simp [v]
            · by_cases hxv : x = v
              · subst hxv; simp [hxu, u]
              · simp [Equiv.swap_apply_of_ne_of_ne hxu hxv, hxu, hxv]
          rw [Fin.lt_def, hval a, hval b]
          by_cases hau : a = u
          · have hbv : b ≠ v := fun hb => hne_pair ⟨hau, hb⟩
            have hbu : b ≠ u := fun hb => by subst hau hb; omega
            have hbv_val : b.val ≠ i + 1 := fun hv => hbv (Fin.ext hv)
            have hau_val : a.val = i := congrArg Fin.val hau
            simp only [hau, ↓reduceIte, hbu, hbv]; omega
          · by_cases hav : a = v
            · have hbu : b ≠ u := fun hb => by
                have h1 := congrArg Fin.val hav; have h2 := congrArg Fin.val hb
                dsimp [u, v] at h1 h2; omega
              have hbv : b ≠ v := fun hb => by subst hav hb; omega
              have hav_val : a.val = i + 1 := congrArg Fin.val hav
              simp only [hav, Ne.symm huv, ↓reduceIte, hbu, hbv]; omega
            · by_cases hbu : b = u
              · have hbu_val : b.val = i := congrArg Fin.val hbu
                simp only [hau, hav, hbu, ↓reduceIte]; omega
              · by_cases hbv : b = v
                · have hbv_val : b.val = i + 1 := congrArg Fin.val hbv
                  have hau_val : a.val ≠ i := fun hv => hau (Fin.ext hv)
                  simp only [hau, hav, hbv, Ne.symm huv, ↓reduceIte]; omega
                · simp only [hau, hav, hbu, hbv, ↓reduceIte]; exact habv
        -- Swapping adjacent `(u, v)` decreases `invCount` by EXACTLY `1`!
        have hinv_sub : invCount τ = invCount τ' + 1 := by
          let S := Finset.univ.filter fun ab : Fin p × Fin p => ab.1 < ab.2 ∧ τ ab.2 < τ ab.1
          let S' := Finset.univ.filter fun ab : Fin p × Fin p => ab.1 < ab.2 ∧ τ' ab.2 < τ' ab.1
          have huv_in : (u, v) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Nat.lt_succ_self i), hadj⟩
          have hcard_eq : (S.erase (u, v)).card = S'.card := by
            refine Finset.card_bij
              (fun ab _ => (Equiv.swap u v ab.1, Equiv.swap u v ab.2))
              (fun ab hab => ?_) (fun ab₁ _ ab₂ _ h => ?_) (fun ab hab => ?_)
            · obtain ⟨hne_uv, hab'⟩ := Finset.mem_erase.mp hab
              obtain ⟨_, hlt1, hlt2⟩ := Finset.mem_filter.mp hab'
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hswap_lt ab.1 ab.2 hlt1 hne_uv, ?_⟩
              simp [τ', Equiv.Perm.mul_apply, hlt2]
            · simp only [Prod.mk.injEq] at h
              exact Prod.ext ((Equiv.swap u v).injective h.1) ((Equiv.swap u v).injective h.2)
            · obtain ⟨_, hlt1, hlt2⟩ := Finset.mem_filter.mp hab
              refine ⟨(Equiv.swap u v ab.1, Equiv.swap u v ab.2), ?_, by simp⟩
              have hne_uv : (Equiv.swap u v ab.1, Equiv.swap u v ab.2) ≠ (u, v) := by
                intro h
                have h1 : ab.1 = v := by
                  have := congrArg (Equiv.swap u v) (congrArg Prod.fst h)
                  simpa using this
                have h2 : ab.2 = u := by
                  have := congrArg (Equiv.swap u v) (congrArg Prod.snd h)
                  simpa using this
                rw [h1, h2] at hlt1
                have hv := Fin.lt_def.mp hlt1
                change i + 1 < i at hv; omega
              have hne_ab : ab ≠ (u, v) := by
                intro heq
                rw [heq] at hlt2
                simp only [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_right] at hlt2
                exact absurd hlt2 (not_lt.mpr (le_of_lt hadj))
              refine Finset.mem_erase.mpr ⟨hne_uv, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hswap_lt ab.1 ab.2 hlt1 hne_ab, ?_⟩⟩
              simpa [τ', Equiv.Perm.mul_apply] using hlt2
          have hce : (S.erase (u, v)).card + 1 = S.card := Finset.card_erase_add_one huv_in
          have hS : invCount τ = S.card := rfl
          have hS' : invCount τ' = S'.card := rfl
          omega
        have hlt_n : invCount τ' < n := by omega
        have hrec := ih (invCount τ') hlt_n τ' rfl
        have hsign_mul : ((Equiv.Perm.sign τ' : ℤ) : ℚ) = -((Equiv.Perm.sign τ : ℤ) : ℚ) := by
          simp [τ', Equiv.Perm.sign_swap huv]
        rw [hsign_mul] at hrec
        have hpar : (n % 2 = 0) ↔ (invCount τ' % 2 ≠ 0) := by omega
        by_cases hmod : n % 2 = 0
        · have hne : invCount τ' % 2 ≠ 0 := hpar.mp hmod
          simp only [hmod, ↓reduceIte]
          simp only [hne, ↓reduceIte] at hrec
          linarith
        · have heq : invCount τ' % 2 = 0 := by omega
          simp only [hmod, ↓reduceIte]
          simp only [heq, ↓reduceIte] at hrec
          linarith
  rw [listPermSign_eq]
  rw [hfold_eq]
  have := hsign_inv (invCount σ) σ rfl
  by_cases h : invCount σ % 2 = 0
  · simp only [beq_iff_eq, h, ↓reduceIte] at this ⊢; exact this
  · simp only [beq_iff_eq, h, ↓reduceIte] at this ⊢; exact this

private lemma pivots_col_eq_self {p : ℕ} {pivs : List (ℕ × ℕ)} (hfull : pivs.length = p)
    (hlt : ∀ pr ∈ pivs, pr.2 < p) (hsorted : (pivs.map Prod.snd).Pairwise (· < ·))
    (a : Fin p) : (pivs[a.val]'(hfull.symm ▸ a.isLt)).2 = a.val := by
  have hstrict : ∀ i j : ℕ, ∀ hi : i < p, ∀ hj : j < p, i < j →
      (pivs[i]'(hfull.symm ▸ hi)).2 < (pivs[j]'(hfull.symm ▸ hj)).2 := by
    intro i j hi hj hij
    have hp := List.pairwise_iff_getElem.mp hsorted i j
      (by rw [List.length_map, hfull]; exact hi)
      (by rw [List.length_map, hfull]; exact hj) hij
    simpa only [List.getElem_map] using hp
  have hge : ∀ k : ℕ, ∀ hk : k < p, k ≤ (pivs[k]'(hfull.symm ▸ hk)).2 := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := hstrict k (k + 1) (by omega) hk (Nat.lt_succ_self k)
      have h2 := ih (by omega); omega
  have hle : ∀ d : ℕ, ∀ hd : d < p, (pivs[p - 1 - d]'(by omega)).2 ≤ p - 1 - d := by
    intro d; induction d with
    | zero =>
      intro hd
      have hltp := hlt (pivs[p - 1]'(by omega)) (List.getElem_mem _)
      simp only [Nat.sub_zero]; omega
    | succ d ih =>
      intro hd
      have h1 := hstrict (p - 1 - (d + 1)) (p - 1 - d) (by omega) (by omega) (by omega)
      have h2 := ih (by omega); omega
  have h1 := hge a.val a.isLt
  have h2 := hle (p - 1 - a.val) (by omega)
  have heq : p - 1 - (p - 1 - a.val) = a.val := by omega
  simp only [heq] at h2; omega

private theorem exists_rrefFullPivotPerm {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℚ}
    {st : List (List ℚ) × List (ℕ × ℕ) × ℚ} (hinv : RREFInv A p st) (hfull : st.2.1.length = p) :
    ∃ σ : Equiv.Perm (Fin p), ∀ a : Fin p,
      (σ a).val = (st.2.1[a.val]'(hfull.symm ▸ a.isLt)).1 := by
  classical
  let fRow : Fin p → Fin p := fun a =>
    ⟨(st.2.1[a.val]'(hfull.symm ▸ a.isLt)).1, (hinv.pivots_lt _ (List.getElem_mem _)).1⟩
  have hfRow_inj : Function.Injective fRow := by
    intro a₁ a₂ heq
    have h := (List.nodup_iff_injective_getElem.mp hinv.pivots_rows_nd)
      (a₁ := ⟨a₁.val, by rw [List.length_map, hfull]; exact a₁.isLt⟩)
      (a₂ := ⟨a₂.val, by rw [List.length_map, hfull]; exact a₂.isLt⟩)
      (by simpa [fRow] using congrArg Fin.val heq)
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  exact ⟨Equiv.ofBijective fRow (Finite.injective_iff_bijective.mp hfRow_inj), fun _ => rfl⟩

/-- Exactness of `ratDet` on any `p × p` rational matrix whose Gauss-Jordan elimination does not
exceed `maxBits`. -/
theorem ratDet_eq_det {p maxBits D₀ B : ℕ} (M : List (List ℚ))
    (hr : M.length = p) (hc : ∀ row ∈ M, row.length = p)
    (hD₀ : 1 ≤ D₀) (hB : 1 ≤ B)
    (hM : ∀ i j, ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * ratMatOfList p p M i j = (z : ℚ))
    (hbits : (p.factorial * (D₀ * B) ^ p).size ≤ maxBits) :
    ratDet maxBits p M = (ratMatOfList p p M).det := by
  classical
  rw [ratDet_eq]
  rw [ratRREFClamped_eq_ratRREF hr hc le_rfl hD₀ hB hM (by simpa using hbits)]
  set st := ratRREF p M
  have hinv : RREFInv (ratMatOfList p p M) p st := rrefInv_foldl hr hc le_rfl
  obtain ⟨E, hEM, _, _, hE_det⟩ := hinv.left_mult
  by_cases hfull : st.2.1.length = p
  · simp only [beq_iff_eq.mpr hfull, ↓reduceIte]
    have hcol_id : ∀ a : Fin p, (st.2.1[a.val]'(hfull.symm ▸ a.isLt)).2 = a.val :=
      pivots_col_eq_self hfull (fun pr hpr => (hinv.pivots_lt pr hpr).2) hinv.pivots_cols_sorted
    obtain ⟨σ, hσ⟩ := exists_rrefFullPivotPerm hinv hfull
    have hcur_perm : (ratMatOfList p p st.1).submatrix σ id = 1 := by
      ext a b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have hu := hinv.pivot_unit (st.2.1[b.val]'(hfull.symm ▸ b.isLt)) (List.getElem_mem _) (σ a)
      have hcb : (⟨(st.2.1[b.val]'(hfull.symm ▸ b.isLt)).2,
          (hinv.pivots_lt _ (List.getElem_mem _)).2⟩ : Fin p) = b := Fin.ext (hcol_id b)
      rw [hcb] at hu
      rw [hu]
      by_cases hab : a = b
      · subst hab; simp [hσ]
      · have hne : (σ a).val ≠ (st.2.1[b.val]'(hfull.symm ▸ b.isLt)).1 := fun h =>
          hab (σ.injective (Fin.ext (h.trans (hσ b).symm)))
        simp [hab, hne]
    have hdet_cur : (ratMatOfList p p st.1).det = ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
      have h1 := congrArg Matrix.det hcur_perm
      rw [Matrix.det_permute, Matrix.det_one] at h1
      -- `sign σ * det = 1`, and `(sign σ)^2 = 1`!
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      calc (ratMatOfList p p st.1).det
          = ((Equiv.Perm.sign σ : ℤ) : ℚ) *
              (((Equiv.Perm.sign σ : ℤ) : ℚ) * (ratMatOfList p p st.1).det) := by
            rw [← mul_assoc, hsq, one_mul]
        _ = ((Equiv.Perm.sign σ : ℤ) : ℚ) * 1 := by
              simpa using congrArg (((Equiv.Perm.sign σ : ℤ) : ℚ) * ·) h1
        _ = ((Equiv.Perm.sign σ : ℤ) : ℚ) := mul_one _
    have hdet_prod : (E : Matrix (Fin p) (Fin p) ℚ).det * (ratMatOfList p p M).det =
        ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
      rw [← Matrix.det_mul, ← hEM, hdet_cur]
    have hE_st := hE_det hfull
    have hsign_eq : listPermSign (st.2.1.map Prod.fst) = ((Equiv.Perm.sign σ : ℤ) : ℚ) :=
      listPermSign_eq_perm_sign σ _ (by simp [hfull]) fun a => by
        rw [List.getD_eq_getElem _ _ (by simp [hfull, a.isLt]), List.getElem_map]
        exact (hσ a).symm
    rw [hsign_eq]
    have hE_ne : (E : Matrix (Fin p) (Fin p) ℚ).det ≠ 0 := left_ne_zero_of_mul_eq_one hE_st
    apply mul_left_cancel₀ hE_ne
    calc (E : Matrix (Fin p) (Fin p) ℚ).det * (((Equiv.Perm.sign σ : ℤ) : ℚ) * st.2.2)
        = ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((E : Matrix (Fin p) (Fin p) ℚ).det * st.2.2) := by ring
      _ = ((Equiv.Perm.sign σ : ℤ) : ℚ) := by rw [hE_st, mul_one]
      _ = (E : Matrix (Fin p) (Fin p) ℚ).det * (ratMatOfList p p M).det := hdet_prod.symm
  · have hbf : (st.2.1.length == p) = false := beq_eq_false_iff_ne.mpr hfull
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    -- Since `st.2.1.length < p`, there exists a row `i₀ ∉ pivotRows`, which is all-zero in `st.1`!
    have hlt_p : st.2.1.length < p := by
      have hsub : ∀ x ∈ st.2.1.map Prod.fst, x ∈ List.range p := fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact List.mem_range.mpr (hinv.pivots_lt q hq).1
      have hcard := Finset.card_le_card (s := (st.2.1.map Prod.fst).toFinset)
        (t := (List.range p).toFinset) fun x hx =>
          List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup hinv.pivots_rows_nd, List.length_map,
        List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
      omega
    have hex_row : ∃ i₀ : Fin p, i₀.val ∉ st.2.1.map Prod.fst := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ (st.2.1.map Prod.fst).toFinset.image
          (fun x => if hx : x < p then (⟨x, hx⟩ : Fin p) else ⟨0, by omega⟩) := by
        intro i _
        refine Finset.mem_image.mpr ⟨i.val, List.mem_toFinset.mpr (hall i), ?_⟩
        simp [i.isLt]
      have hcard := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hinv.pivots_rows_nd, List.length_map] at hcard
      omega
    obtain ⟨i₀, hi₀⟩ := hex_row
    have hzero_row : ∀ j : Fin p, ratMatOfList p p st.1 i₀ j = 0 := by
      intro j
      by_cases hj : j.val ∈ st.2.1.map Prod.snd
      · obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hj
        have hu := hinv.pivot_unit q hq i₀
        have hj_eq : (⟨q.2, (hinv.pivots_lt q hq).2⟩ : Fin p) = j := Fin.ext hqeq
        rw [hj_eq] at hu
        have hne : i₀.val ≠ q.1 := fun h => hi₀ (List.mem_map.mpr ⟨q, hq, h.symm⟩)
        simpa [hne] using hu
      · exact hinv.nonpivot_zero j j.isLt hj i₀ hi₀
    have hdet_zero : (ratMatOfList p p st.1).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i₀ hzero_row
    rw [hEM, Matrix.det_mul] at hdet_zero
    have hE_ne : (E : Matrix (Fin p) (Fin p) ℚ).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp E.isUnit |>.ne_zero
    exact ((mul_eq_zero.mp hdet_zero).resolve_left hE_ne).symm

/-- Exact specification of `ratSolve`: returns `some x` iff `M` is nonsingular, and then
`x.length = p` and `M *ᵥ x = b`. -/
theorem ratSolve_spec {p maxBits D₀ B : ℕ} (M : List (List ℚ)) (b : List ℚ)
    (hD₀ : 1 ≤ D₀) (hB : 1 ≤ B)
    (hM : ∀ i j : Fin p, ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * ratMatOfList p p M i j = (z : ℚ))
    (hb : ∀ i : Fin p, ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * ratVecOfList p b i = (z : ℚ))
    (hbits : (p.factorial * (D₀ * B) ^ p).size ≤ maxBits) :
    ((ratMatOfList p p M).det ≠ 0 ↔ (ratSolve maxBits p M b).isSome) ∧
    ∀ x, ratSolve maxBits p M b = some x →
      x.length = p ∧ (ratMatOfList p p M).mulVec (ratVecOfList p x) = ratVecOfList p b := by
  classical
  set aug := (List.range p).map fun i =>
    ((List.range p).map fun j => (M.getD i []).getD j 0) ++ [b.getD i 0]
  have haug_r : aug.length = p := by simp [aug]
  have haug_c : ∀ row ∈ aug, row.length = p + 1 := by
    intro row hrow
    simp only [aug, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow; simp
  have haug_apply : ∀ (i : Fin p) (j : Fin (p + 1)),
      ratMatOfList p (p + 1) aug i j =
        if hj : j.val < p then ratMatOfList p p M i ⟨j.val, hj⟩ else ratVecOfList p b i := by
    intro i j
    simp only [ratMatOfList_apply, ratVecOfList_apply]
    rw [List.getD_eq_getElem (l := aug) _ (by simp [aug, i.isLt])]
    dsimp only [aug]
    rw [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]
    by_cases hj : j.val < p
    · rw [List.getElem_append_left (by simp [hj])]
      simp [hj]
    · have hjp : j.val = p := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp [hj]
  have haug_bound : ∀ (i : Fin p) (j : Fin (p + 1)),
      ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * ratMatOfList p (p + 1) aug i j = (z : ℚ) := by
    intro i j; rw [haug_apply]
    split_ifs with hj
    · exact hM i ⟨j.val, hj⟩
    · exact hb i
  have hcl : ratRREFClamped maxBits p aug = ratRREF p aug :=
    ratRREFClamped_eq_ratRREF haug_r haug_c (Nat.le_succ p) hD₀ hB haug_bound
      (by simpa [min_eq_left (Nat.le_succ p)] using hbits)
  set st := ratRREF p aug
  have hinv : RREFInv (ratMatOfList p (p + 1) aug) p st :=
    rrefInv_foldl haug_r haug_c (Nat.le_succ p)
  obtain ⟨E, hEM, _, _, _⟩ := hinv.left_mult
  have hleft_eq : (fun i j : Fin p => ratMatOfList p (p + 1) st.1 i ⟨j.val, by omega⟩) =
      (E : Matrix (Fin p) (Fin p) ℚ) * ratMatOfList p p M := by
    ext i j
    have h := congrFun (congrFun hEM i) ⟨j.val, by omega⟩
    rw [h, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [haug_apply l ⟨j.val, by omega⟩]; simp [j.isLt]
  have hright_eq : (fun i : Fin p => ratMatOfList p (p + 1) st.1 i ⟨p, Nat.lt_succ_self p⟩) =
      (E : Matrix (Fin p) (Fin p) ℚ).mulVec (ratVecOfList p b) := by
    ext i
    have h := congrFun (congrFun hEM i) ⟨p, Nat.lt_succ_self p⟩
    rw [h, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [haug_apply l ⟨p, Nat.lt_succ_self p⟩]; simp
  have hsolve_eq : ratSolve maxBits p M b =
      if st.2.1.length == p then
        some ((List.range p).map fun col =>
          match st.2.1.find? fun prc => prc.2 == col with
          | some (pr, _) => (st.1.getD pr []).getD p 0
          | none => 0)
      else none := by
    rw [ratSolve_eq]; dsimp only
    change (let st := ratRREFClamped maxBits p aug; _) = _
    rw [hcl]; rfl
  have hdet_iff : (ratMatOfList p p M).det ≠ 0 ↔ st.2.1.length = p := by
    have hE_ne : (E : Matrix (Fin p) (Fin p) ℚ).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp E.isUnit |>.ne_zero
    constructor
    · intro hdet
      by_contra hne
      have hlt_p : st.2.1.length < p := by
        have hsub : ∀ x ∈ st.2.1.map Prod.fst, x ∈ List.range p := fun x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact List.mem_range.mpr (hinv.pivots_lt q hq).1
        have hcard := Finset.card_le_card (s := (st.2.1.map Prod.fst).toFinset)
          (t := (List.range p).toFinset) fun x hx =>
            List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
        rw [List.toFinset_card_of_nodup hinv.pivots_rows_nd, List.length_map,
          List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
        omega
      have hex_row : ∃ i₀ : Fin p, i₀.val ∉ st.2.1.map Prod.fst := by
        by_contra hall; push Not at hall
        have hsub : Finset.univ ⊆ (st.2.1.map Prod.fst).toFinset.image
            (fun x => if hx : x < p then (⟨x, hx⟩ : Fin p) else ⟨0, by omega⟩) := by
          intro i _
          exact Finset.mem_image.mpr ⟨i.val, List.mem_toFinset.mpr (hall i), by simp [i.isLt]⟩
        have hcard := le_trans (Finset.card_le_card hsub) Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin,
          List.toFinset_card_of_nodup hinv.pivots_rows_nd, List.length_map] at hcard
        omega
      obtain ⟨i₀, hi₀⟩ := hex_row
      have hzero_row : ∀ j : Fin p,
          ((E : Matrix (Fin p) (Fin p) ℚ) * ratMatOfList p p M) i₀ j = 0 := by
        intro j
        rw [← congrFun (congrFun hleft_eq i₀) j]
        by_cases hj : j.val ∈ st.2.1.map Prod.snd
        · obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hj
          have hu := hinv.pivot_unit q hq i₀
          have hj_eq : (⟨q.2, by have := (hinv.pivots_lt q hq).2; omega⟩ : Fin (p + 1)) =
              ⟨j.val, by omega⟩ := Fin.ext hqeq
          rw [hj_eq] at hu
          have hne' : i₀.val ≠ q.1 := fun h => hi₀ (List.mem_map.mpr ⟨q, hq, h.symm⟩)
          simpa [hne'] using hu
        · exact hinv.nonpivot_zero ⟨j.val, by omega⟩ j.isLt hj i₀ hi₀
      have h0 := Matrix.det_eq_zero_of_row_eq_zero i₀ hzero_row
      rw [Matrix.det_mul] at h0
      exact hdet ((mul_eq_zero.mp h0).resolve_left hE_ne)
    · intro hfull
      have hcol_id : ∀ a : Fin p, (st.2.1[a.val]'(hfull.symm ▸ a.isLt)).2 = a.val :=
        pivots_col_eq_self hfull (fun pr hpr => (hinv.pivots_lt pr hpr).2) hinv.pivots_cols_sorted
      obtain ⟨σ, hσ⟩ := exists_rrefFullPivotPerm hinv hfull
      have hperm : ((E : Matrix (Fin p) (Fin p) ℚ) * ratMatOfList p p M).submatrix σ id = 1 := by
        ext a b
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        rw [← congrFun (congrFun hleft_eq (σ a)) b]
        have hu := hinv.pivot_unit (st.2.1[b.val]'(hfull.symm ▸ b.isLt)) (List.getElem_mem _) (σ a)
        have hb_lt : (st.2.1[b.val]'(hfull.symm ▸ b.isLt)).2 < p + 1 :=
          Nat.lt_succ_of_lt (hinv.pivots_lt _ (List.getElem_mem _)).2
        have hcb : (⟨(st.2.1[b.val]'(hfull.symm ▸ b.isLt)).2, hb_lt⟩ : Fin (p + 1)) =
            ⟨b.val, by omega⟩ := Fin.ext (hcol_id b)
        rw [hcb] at hu
        rw [hu]
        by_cases hab : a = b
        · subst hab; simp [hσ]
        · have hne : (σ a).val ≠ (st.2.1[b.val]'(hfull.symm ▸ b.isLt)).1 := fun h =>
            hab (σ.injective (Fin.ext (h.trans (hσ b).symm)))
          simp [hab, hne]
      intro h0
      have hd := congrArg Matrix.det hperm
      rw [Matrix.det_permute, Matrix.det_mul, h0, mul_zero, mul_zero, Matrix.det_one] at hd
      exact zero_ne_one hd
  refine ⟨?_, ?_⟩
  · rw [hdet_iff, hsolve_eq]
    by_cases h : st.2.1.length = p <;> simp [h]
  · intro x hx
    rw [hsolve_eq] at hx
    by_cases hfull : st.2.1.length = p
    · simp only [beq_iff_eq.mpr hfull, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      refine ⟨by simp, ?_⟩
      -- Show `E * (M *ᵥ x) = E * b`, then cancel the invertible matrix `E`!
      have hcol_id : ∀ a : Fin p, (st.2.1[a.val]'(hfull.symm ▸ a.isLt)).2 = a.val :=
        pivots_col_eq_self hfull (fun pr hpr => (hinv.pivots_lt pr hpr).2) hinv.pivots_cols_sorted
      have hfind_col : ∀ col : Fin p,
          st.2.1.find? (fun prc => prc.2 == col.val) =
            some (st.2.1[col.val]'(hfull.symm ▸ col.isLt)) := by
        intro col
        have hmem : st.2.1[col.val]'(hfull.symm ▸ col.isLt) ∈ st.2.1 := List.getElem_mem _
        have hpred : ((st.2.1[col.val]'(hfull.symm ▸ col.isLt)).2 == col.val) = true :=
          beq_iff_eq.mpr (hcol_id col)
        cases hf : st.2.1.find? (fun prc => prc.2 == col.val) with
        | none =>
          exact absurd hpred (List.find?_eq_none.mp hf _ hmem)
        | some prc =>
          have hmem' := List.mem_of_find?_eq_some hf
          have hfs := List.find?_some hf
          simp only [beq_iff_eq] at hfs
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem'
          have hidx_eq : idx = col.val := by
            have hc := hcol_id ⟨idx, hfull ▸ hidx⟩
            dsimp only at hc; omega
          congr 1; simp [hidx_eq]
      set xList := (List.range p).map fun c =>
        match st.2.1.find? fun prc => prc.2 == c with
        | some (pr, _) => (st.1.getD pr []).getD p 0
        | none => 0
      have hx_apply : ∀ col : Fin p,
          ratVecOfList p xList col =
          ratMatOfList p (p + 1) st.1
            ⟨(st.2.1[col.val]'(hfull.symm ▸ col.isLt)).1,
              (hinv.pivots_lt _ (List.getElem_mem _)).1⟩ ⟨p, Nat.lt_succ_self p⟩ := by
        intro col
        simp only [ratVecOfList_apply, ratMatOfList_apply]; dsimp only [xList]
        rw [List.getD_eq_getElem _ _ (by simp [col.isLt]), List.getElem_map, List.getElem_range,
          hfind_col col]
      have hEmul : (E : Matrix (Fin p) (Fin p) ℚ).mulVec
          ((ratMatOfList p p M).mulVec (ratVecOfList p xList)) =
          (E : Matrix (Fin p) (Fin p) ℚ).mulVec (ratVecOfList p b) := by
        rw [Matrix.mulVec_mulVec, ← hleft_eq, ← hright_eq]
        ext i
        -- Every `i : Fin p` is the pivot row of some unique `c : Fin p`!
        obtain ⟨σ, hσ⟩ := exists_rrefFullPivotPerm hinv hfull
        obtain ⟨c, hc_eq⟩ := σ.surjective i
        change ∑ j : Fin p, ratMatOfList p (p + 1) st.1 i ⟨j.val, by omega⟩ *
            ratVecOfList p xList j = ratMatOfList p (p + 1) st.1 i ⟨p, Nat.lt_succ_self p⟩
        rw [Finset.sum_eq_single c]
        · have hu := hinv.pivot_unit (st.2.1[c.val]'(hfull.symm ▸ c.isLt)) (List.getElem_mem _) i
          have hcc : (⟨(st.2.1[c.val]'(hfull.symm ▸ c.isLt)).2, by
              rw [hcol_id c]; omega⟩ : Fin (p + 1)) =
              ⟨c.val, by omega⟩ := Fin.ext (hcol_id c)
          rw [hcc] at hu
          have hi_val : i.val = (st.2.1[c.val]'(hfull.symm ▸ c.isLt)).1 :=
            (congrArg Fin.val hc_eq.symm).trans (hσ c)
          rw [hu]; simp only [hi_val, ↓reduceIte, one_mul]
          rw [hx_apply c]
          exact congrArg (fun r => ratMatOfList p (p + 1) st.1 r ⟨p, Nat.lt_succ_self p⟩)
            ((Fin.ext (hσ c).symm).trans hc_eq)
        · intro j _ hjc
          have hu := hinv.pivot_unit (st.2.1[j.val]'(hfull.symm ▸ j.isLt)) (List.getElem_mem _) i
          have hcj : (⟨(st.2.1[j.val]'(hfull.symm ▸ j.isLt)).2, by
              rw [hcol_id j]; omega⟩ : Fin (p + 1)) =
              ⟨j.val, by omega⟩ := Fin.ext (hcol_id j)
          rw [hcj] at hu
          have hne : i.val ≠ (st.2.1[j.val]'(hfull.symm ▸ j.isLt)).1 := fun h =>
            hjc (σ.injective (Fin.ext ((hσ j).trans (h.symm.trans (congrArg Fin.val hc_eq.symm)))))
          rw [hu]; simp only [hne, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ c) h
      have hleft_inv := congrArg ((↑E⁻¹ : Matrix (Fin p) (Fin p) ℚ).mulVec) hEmul
      simpa [Matrix.mulVec_mulVec] using hleft_inv
    · simp [beq_eq_false_iff_ne.mpr hfull] at hx

/-- Exact specification of `ratInv`: returns `some N` iff `M` is nonsingular, and then `N` is a
`p × p` matrix with `M * N = 1` and `N * M = 1`. -/
theorem ratInv_spec {p maxBits D₀ B : ℕ} (M : List (List ℚ))
    (hD₀ : 1 ≤ D₀) (hB : 1 ≤ B)
    (hM : ∀ i j : Fin p, ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * ratMatOfList p p M i j = (z : ℚ))
    (hbits : (p.factorial * (D₀ * max B D₀) ^ p).size ≤ maxBits) :
    ((ratMatOfList p p M).det ≠ 0 ↔ (ratInv maxBits p M).isSome) ∧
    ∀ N, ratInv maxBits p M = some N →
      N.length = p ∧ (∀ row ∈ N, row.length = p) ∧
      ratMatOfList p p M * ratMatOfList p p N = 1 ∧
      ratMatOfList p p N * ratMatOfList p p M = 1 := by
  classical
  set aug := (List.range p).map fun i =>
    ((List.range p).map fun j => (M.getD i []).getD j 0) ++
    ((List.range p).map fun j => if i == j then (1 : ℚ) else 0)
  have haug_r : aug.length = p := by simp [aug]
  have haug_c : ∀ row ∈ aug, row.length = p + p := by
    intro row hrow
    simp only [aug, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow; simp
  have haug_apply : ∀ (i : Fin p) (j : Fin (p + p)),
      ratMatOfList p (p + p) aug i j =
        if hj : j.val < p then ratMatOfList p p M i ⟨j.val, hj⟩
        else if i.val = j.val - p then 1 else 0 := by
    intro i j
    simp only [ratMatOfList_apply]
    rw [List.getD_eq_getElem (l := aug) _ (by simp [aug, i.isLt])]
    dsimp only [aug]
    rw [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]
    by_cases hj : j.val < p
    · rw [List.getElem_append_left (by simp [hj])]; simp [hj]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, hj,
        ↓reduceDIte]
      by_cases heq : i.val = j.val - p <;> simp [heq]
  have haug_bound : ∀ (i : Fin p) (j : Fin (p + p)),
      ∃ z : ℤ, z.natAbs ≤ max B D₀ ∧ (D₀ : ℚ) * ratMatOfList p (p + p) aug i j = (z : ℚ) := by
    intro i j; rw [haug_apply]
    split_ifs with hj heq
    · obtain ⟨z, hz, hze⟩ := hM i ⟨j.val, hj⟩
      exact ⟨z, le_trans hz (le_max_left _ _), hze⟩
    · exact ⟨(D₀ : ℤ), by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  have hcl : ratRREFClamped maxBits p aug = ratRREF p aug :=
    ratRREFClamped_eq_ratRREF haug_r haug_c (by omega) hD₀ (le_trans hB (le_max_left _ _))
      haug_bound (by simpa [min_eq_left (Nat.le_add_right p p)] using hbits)
  set st := ratRREF p aug
  have hinv : RREFInv (ratMatOfList p (p + p) aug) p st :=
    rrefInv_foldl haug_r haug_c (k := p) (by omega)
  obtain ⟨E, hEM, _, _, _⟩ := hinv.left_mult
  have hleft_eq : (fun i j : Fin p => ratMatOfList p (p + p) st.1 i ⟨j.val, by omega⟩) =
      (E : Matrix (Fin p) (Fin p) ℚ) * ratMatOfList p p M := by
    ext i j
    have h := congrFun (congrFun hEM i) ⟨j.val, by omega⟩
    rw [h, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [haug_apply]; simp [j.isLt]
  have hright_eq : (fun i j : Fin p => ratMatOfList p (p + p) st.1 i ⟨p + j.val, by omega⟩) =
      (E : Matrix (Fin p) (Fin p) ℚ) := by
    ext i j
    have h := congrFun (congrFun hEM i) ⟨p + j.val, by omega⟩
    rw [h, Matrix.mul_apply]
    trans ∑ l : Fin p, (E : Matrix (Fin p) (Fin p) ℚ) i l * (if l = j then 1 else 0)
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [haug_apply]
      have hnot : ¬ (p + j.val < p) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      by_cases hlj : l = j
      · subst hlj; simp
      · have hv : l.val ≠ j.val := fun hv => hlj (Fin.ext hv)
        simp [hlj, hv]
    · simp
  have hfull_iff : (ratMatOfList p p M).det ≠ 0 ↔ st.2.1.length = p := by
    let leftM : Matrix (Fin p) (Fin p) ℚ :=
      Matrix.of fun i j => ratMatOfList p (p + p) st.1 i ⟨j.val, by omega⟩
    have hE_det : (E : Matrix (Fin p) (Fin p) ℚ).det ≠ 0 := by
      have h1 := congrArg Matrix.det E.mul_inv
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact left_ne_zero_of_mul_eq_one h1
    have hdet_eq : leftM.det =
        (E : Matrix (Fin p) (Fin p) ℚ).det * (ratMatOfList p p M).det := by
      have hlm : leftM = (E : Matrix (Fin p) (Fin p) ℚ) * ratMatOfList p p M := hleft_eq
      rw [hlm, Matrix.det_mul]
    have hlen_le : st.2.1.length ≤ p := by
      have hsub : ∀ x ∈ st.2.1.map Prod.snd, x ∈ List.range p := fun x hx => by
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
        exact List.mem_range.mpr (hinv.pivots_lt pr hpr).2
      have hcard := Finset.card_le_card (s := (st.2.1.map Prod.snd).toFinset)
        (t := (List.range p).toFinset) fun x hx =>
          List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup hinv.pivots_cols_nd, List.length_map,
        List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
      exact hcard
    constructor
    · intro hM_ne
      by_contra hlt
      have hlt' : st.2.1.length < p := by omega
      have hex_row : ∃ i : Fin p, i.val ∉ st.2.1.map Prod.fst := by
        by_contra hall
        push Not at hall
        have hsub : ∀ x ∈ List.range p, x ∈ st.2.1.map Prod.fst := fun x hx =>
          hall ⟨x, List.mem_range.mp hx⟩
        have hcard := Finset.card_le_card (s := (List.range p).toFinset)
          (t := (st.2.1.map Prod.fst).toFinset) fun x hx =>
            List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
        rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range,
          List.toFinset_card_of_nodup hinv.pivots_rows_nd, List.length_map] at hcard
        omega
      obtain ⟨i₀, hi₀⟩ := hex_row
      have hrow0 : ∀ j : Fin p, leftM i₀ j = 0 := by
        intro j
        change ratMatOfList p (p + p) st.1 i₀ ⟨j.val, by omega⟩ = 0
        by_cases hj : j.val ∈ st.2.1.map Prod.snd
        · obtain ⟨pr, hpr, hpeq⟩ := List.mem_map.mp hj
          have hu := hinv.pivot_unit pr hpr i₀
          have hne : i₀.val ≠ pr.1 := fun h => hi₀ (List.mem_map.mpr ⟨pr, hpr, h.symm⟩)
          have hjj : (⟨pr.2, by have := (hinv.pivots_lt pr hpr).2; omega⟩ : Fin (p + p)) =
              ⟨j.val, by omega⟩ := Fin.ext hpeq
          rw [hjj] at hu; simp [hne, hu]
        · exact hinv.nonpivot_zero ⟨j.val, by omega⟩ j.isLt hj i₀ hi₀
      have hdet0 : leftM.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0
      rw [hdet0] at hdet_eq
      exact mul_ne_zero hE_det hM_ne hdet_eq.symm
    · intro hfull
      have hcol_id : ∀ a : Fin p, (st.2.1[a.val]'(hfull.symm ▸ a.isLt)).2 = a.val :=
        pivots_col_eq_self hfull (fun pr hpr => (hinv.pivots_lt pr hpr).2) hinv.pivots_cols_sorted
      obtain ⟨eσ, heσ⟩ := exists_rrefFullPivotPerm hinv hfull
      have hperm : leftM = Matrix.submatrix (1 : Matrix (Fin p) (Fin p) ℚ) id eσ := by
        ext i j
        change ratMatOfList p (p + p) st.1 i ⟨j.val, by omega⟩ = _
        have hu := hinv.pivot_unit (st.2.1[j.val]'(hfull.symm ▸ j.isLt)) (List.getElem_mem _) i
        have hj_lt : (st.2.1[j.val]'(hfull.symm ▸ j.isLt)).2 < p + p :=
          lt_of_lt_of_le (hinv.pivots_lt _ (List.getElem_mem _)).2 (Nat.le_add_right p p)
        have hjj : (⟨(st.2.1[j.val]'(hfull.symm ▸ j.isLt)).2, hj_lt⟩ : Fin (p + p)) =
            ⟨j.val, by omega⟩ := Fin.ext (hcol_id j)
        rw [hjj] at hu
        rw [hu, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        by_cases h : i = eσ j
        · subst h
          have he : (eσ j).val = (st.2.1[j.val]'(hfull.symm ▸ j.isLt)).1 := heσ j
          simp [he]
        · have hne1 : i.val ≠ (st.2.1[j.val]'(hfull.symm ▸ j.isLt)).1 := fun hv =>
            h (Fin.ext (hv.trans (heσ j).symm))
          simp [h, hne1]
      have hdet_ne : leftM.det ≠ 0 := by
        rw [hperm]
        have htr : (Matrix.submatrix (1 : Matrix (Fin p) (Fin p) ℚ) id eσ).transpose =
            Matrix.submatrix (1 : Matrix (Fin p) (Fin p) ℚ) eσ id := by
          ext i j; simp [Matrix.one_apply, eq_comm]
        rw [← Matrix.det_transpose, htr, Matrix.det_permute, Matrix.det_one, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign eσ) with hs | hs <;> simp [hs]
      intro hM0
      rw [hM0, mul_zero] at hdet_eq
      exact hdet_ne hdet_eq
  refine ⟨?_, ?_⟩
  · rw [ratInv_eq]; dsimp only
    rw [hcl]
    rw [hfull_iff]
    by_cases h : st.2.1.length = p <;> simp [h]
  · intro N hN
    rw [ratInv_eq] at hN; dsimp only at hN
    rw [hcl] at hN
    change (if st.2.1.length == p then some _ else none) = some N at hN
    by_cases hfull : st.2.1.length = p
    · simp only [hfull, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hN
      subst hN
      have hcol_id : ∀ a : Fin p, (st.2.1[a.val]'(hfull.symm ▸ a.isLt)).2 = a.val :=
        pivots_col_eq_self hfull (fun pr hpr => (hinv.pivots_lt pr hpr).2) hinv.pivots_cols_sorted
      have hfind_col : ∀ col : Fin p,
          (st.2.1.find? fun prc => prc.2 == col.val) =
          some (st.2.1[col.val]'(hfull.symm ▸ col.isLt)) := by
        intro col
        cases hf : st.2.1.find? fun prc => prc.2 == col.val with
        | none =>
          have hmem : st.2.1[col.val]'(hfull.symm ▸ col.isLt) ∈ st.2.1 := List.getElem_mem _
          have hpred : ((st.2.1[col.val]'(hfull.symm ▸ col.isLt)).2 == col.val) = true :=
            beq_iff_eq.mpr (hcol_id col)
          exact absurd hpred (List.find?_eq_none.mp hf _ hmem)
        | some prc =>
          have hmem' := List.mem_of_find?_eq_some hf
          have hfs := List.find?_some hf
          simp only [beq_iff_eq] at hfs
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem'
          have hidx_eq : idx = col.val := by
            have hc := hcol_id ⟨idx, hfull ▸ hidx⟩
            dsimp only at hc; omega
          congr 1; simp [hidx_eq]
      obtain ⟨fRow, hfRow⟩ := exists_rrefFullPivotPerm hinv hfull
      set Nmat := ((List.range p).map fun col =>
        match st.2.1.find? fun prc => prc.2 == col with
        | some (pr, _) => (List.range p).map fun j => (st.1.getD pr []).getD (p + j) 0
        | none => List.replicate p 0)
      have hN_apply : ∀ col l : Fin p,
          ratMatOfList p p Nmat col l = (E : Matrix (Fin p) (Fin p) ℚ) (fRow col) l := by
        intro col l
        simp only [ratMatOfList_apply]
        rw [List.getD_eq_getElem (l := Nmat) _ (by simp [Nmat, col.isLt])]
        dsimp only [Nmat]
        rw [List.getElem_map, List.getElem_range, hfind_col col]
        rw [List.getD_eq_getElem _ _ (by simp [l.isLt]), List.getElem_map, List.getElem_range]
        have := congrFun (congrFun hright_eq (fRow col)) l
        simpa [ratMatOfList_apply, hfRow col] using this
      have hNM : ratMatOfList p p Nmat * ratMatOfList p p M = 1 := by
        ext col j
        rw [Matrix.mul_apply, Matrix.one_apply]
        calc ∑ l : Fin p, ratMatOfList p p Nmat col l * ratMatOfList p p M l j
            = ∑ l : Fin p, (E : Matrix (Fin p) (Fin p) ℚ) (fRow col) l * ratMatOfList p p M l j :=
              Finset.sum_congr rfl fun l _ => by rw [hN_apply col l]
          _ = ((E : Matrix (Fin p) (Fin p) ℚ) * ratMatOfList p p M) (fRow col) j :=
              (Matrix.mul_apply (M := (E : Matrix (Fin p) (Fin p) ℚ))
                (N := ratMatOfList p p M) (i := fRow col) (k := j)).symm
          _ = ratMatOfList p (p + p) st.1 (fRow col) ⟨j.val, by omega⟩ :=
              (congrFun (congrFun hleft_eq (fRow col)) j).symm
          _ = if col = j then 1 else 0 := by
              have hu := hinv.pivot_unit (st.2.1[j.val]'(hfull.symm ▸ j.isLt))
                (List.getElem_mem _) (fRow col)
              have hj_lt : (st.2.1[j.val]'(hfull.symm ▸ j.isLt)).2 < p + p :=
                lt_of_lt_of_le (hinv.pivots_lt _ (List.getElem_mem _)).2 (Nat.le_add_right p p)
              have hjj : (⟨(st.2.1[j.val]'(hfull.symm ▸ j.isLt)).2, hj_lt⟩ : Fin (p + p)) =
                  ⟨j.val, by omega⟩ := Fin.ext (hcol_id j)
              rw [hjj] at hu
              rw [hu]
              by_cases hcj : col = j
              · subst hcj; simp [hfRow]
              · have hne : (fRow col).val ≠ (st.2.1[j.val]'(hfull.symm ▸ j.isLt)).1 := fun hv =>
                  hcj (fRow.injective (Fin.ext (hv.trans (hfRow j).symm)))
                simp [hcj, hne]
      have hMN : ratMatOfList p p M * ratMatOfList p p Nmat = 1 := by
        have hM_unit : IsUnit (ratMatOfList p p M).det :=
          isUnit_iff_ne_zero.mpr (hfull_iff.mpr hfull)
        have hM_inv : ratMatOfList p p M * (ratMatOfList p p M)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ hM_unit
        have hN_eq : ratMatOfList p p Nmat = (ratMatOfList p p M)⁻¹ := by
          calc ratMatOfList p p Nmat
              = ratMatOfList p p Nmat * 1 := (Matrix.mul_one _).symm
            _ = ratMatOfList p p Nmat * (ratMatOfList p p M * (ratMatOfList p p M)⁻¹) := by
                rw [hM_inv]
            _ = (ratMatOfList p p Nmat * ratMatOfList p p M) * (ratMatOfList p p M)⁻¹ :=
                (Matrix.mul_assoc _ _ _).symm
            _ = (ratMatOfList p p M)⁻¹ := by rw [hNM, Matrix.one_mul]
        rw [hN_eq]; exact hM_inv
      refine ⟨by simp, fun row hrow => ?_, hMN, hNM⟩
      simp only [List.mem_map, List.mem_range] at hrow
      obtain ⟨col, hcol, rfl⟩ := hrow
      rw [hfind_col ⟨col, hcol⟩]; simp
    · simp [beq_eq_false_iff_ne.mpr hfull] at hN

/-- Exact specification of `ratNullVec`: for an `r × p` rational matrix `D` with common
denominator `D₀ ≥ 1` and numerators bounded by `B ≥ 1`, `ratNullVec maxBits p D` returns `some h`
iff `D` has a nontrivial right kernel vector, and then `h ∈ ℤ^p \ {0}` satisfies `D *ᵥ h = 0` with
explicit entry bound `((min r p)! * (D₀ * B)^(min r p)) ^ (p + 1)`. -/
theorem ratNullVec_spec {r p maxBits D₀ B : ℕ} (D : List (List ℚ))
    (hDr : D.length = r) (hD₀ : 1 ≤ D₀) (hB : 1 ≤ B)
    (hD : ∀ (i : Fin r) (j : Fin p),
      ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * ratMatOfList r p D i j = (z : ℚ))
    (hbits : ((min r p).factorial * (D₀ * B) ^ (min r p)).size ≤ maxBits) :
    ((∃ v : Fin p → ℚ, v ≠ 0 ∧ (ratMatOfList r p D).mulVec v = 0) ↔
      (ratNullVec maxBits p D).isSome) ∧
    ∀ h, ratNullVec maxBits p D = some h →
      h.length = p ∧ (∃ j : Fin p, h.getD j.val 0 ≠ 0) ∧
      (ratMatOfList r p D).mulVec (fun j => (h.getD j.val 0 : ℚ)) = 0 ∧
      ∀ j : Fin p, (h.getD j.val 0).natAbs ≤
        ((min r p).factorial * (D₀ * B) ^ (min r p)) ^ (p + 1) := by
  classical
  set rect := D.map fun row => (List.range p).map fun j => row.getD j 0
  have hrect_r : rect.length = r := by simp [rect, hDr]
  have hrect_c : ∀ row ∈ rect, row.length = p := by
    intro row hrow
    simp only [rect, List.mem_map] at hrow
    obtain ⟨_, _, rfl⟩ := hrow; simp
  have hrect_mat : ratMatOfList r p rect = ratMatOfList r p D := by
    ext i j
    simp only [ratMatOfList_apply]
    rw [List.getD_eq_getElem (l := rect) _ (by simp [rect, hDr, i.isLt])]
    dsimp only [rect]
    rw [List.getElem_map,
      List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem (l := D) _ (hDr.symm ▸ i.isLt)]
  have hrect_bound : ∀ (i : Fin r) (j : Fin p),
      ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * ratMatOfList r p rect i j = (z : ℚ) := by
    rw [hrect_mat]; exact hD
  have hcl : ratRREFClamped maxBits p rect = ratRREF p rect :=
    ratRREFClamped_eq_ratRREF hrect_r hrect_c le_rfl hD₀ hB hrect_bound hbits
  set st := ratRREF p rect
  have hinv : RREFInv (ratMatOfList r p rect) p st := rrefInv_foldl hrect_r hrect_c (k := p) le_rfl
  obtain ⟨E, hEM, _, _, _⟩ := hinv.left_mult
  rw [hrect_mat] at hEM
  have hbound_st := rrefInv_entry_bound le_rfl hinv hD₀ hB hrect_bound
  set bound := (min r p).factorial * (D₀ * B) ^ (min r p)
  have hbound_pos : 1 ≤ bound :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.mul_pos hD₀ hB) _)
  -- Helper: given a free column `c₀ < p` (`c₀ ∉ st.2.1.map Prod.snd`), the constructed `w` and `h`
  -- satisfy all properties.
  have hsome_spec : ∀ c₀ : ℕ,
      ((List.range p).find? fun c => !(st.2.1.any fun prc => prc.2 == c)) = some c₀ →
      let w : List ℚ := (List.range p).map fun col =>
        if col == c₀ then 1
        else
          match st.2.1.find? fun prc => prc.2 == col with
          | some (pr, _) => -((st.1.getD pr []).getD c₀ 0)
          | none => 0
      let denProd : ℤ := w.foldl (fun acc q => acc * (q.den : ℤ)) 1
      let h : List ℤ := w.map fun q => q.num * (denProd / (q.den : ℤ))
      h.length = p ∧ (∃ j : Fin p, h.getD j.val 0 ≠ 0) ∧
      (ratMatOfList r p D).mulVec (fun j => (h.getD j.val 0 : ℚ)) = 0 ∧
      ∀ j : Fin p, (h.getD j.val 0).natAbs ≤ bound ^ (p + 1) := by
    intro c₀ hc₀
    have hc₀_mem : c₀ ∈ List.range p := List.mem_of_find?_eq_some hc₀
    have hc₀_lt : c₀ < p := List.mem_range.mp hc₀_mem
    have hc₀_free : c₀ ∉ st.2.1.map Prod.snd := by
      have hp := List.find?_some hc₀
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hp
      intro hm
      obtain ⟨prc, hprc, hpeq⟩ := List.mem_map.mp hm
      exact hp prc hprc hpeq
    dsimp only
    set w : List ℚ := (List.range p).map fun col =>
      if col == c₀ then 1
      else
        match st.2.1.find? fun prc => prc.2 == col with
        | some (pr, _) => -((st.1.getD pr []).getD c₀ 0)
        | none => 0
    set denProd : ℤ := w.foldl (fun acc q => acc * (q.den : ℤ)) 1
    set h : List ℤ := w.map fun q => q.num * (denProd / (q.den : ℤ))
    have hw_len : w.length = p := by simp [w]
    have hh_len : h.length = p := by simp [h, hw_len]
    -- Product helper for `foldl (fun acc q => acc * q.den) init`
    have hfold_prod : ∀ (L : List ℚ) (init : ℤ),
        L.foldl (fun acc q => acc * (q.den : ℤ)) init =
        init * (L.map fun q => (q.den : ℤ)).prod := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons q L ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
    have hdenProd_eq : denProd = (w.map fun q => (q.den : ℤ)).prod := by
      simpa [denProd] using hfold_prod w 1
    have hdenProd_pos : 1 ≤ denProd := by
      rw [hdenProd_eq]
      have hpos : ∀ L : List ℚ, 1 ≤ (L.map fun q => (q.den : ℤ)).prod := by
        intro L; induction L with
        | nil => simp
        | cons q L ih =>
          simp only [List.map_cons, List.prod_cons]
          have hq : (1 : ℤ) ≤ (q.den : ℤ) := by exact_mod_cast q.pos
          nlinarith
      exact hpos w
    have hden_dvd : ∀ q ∈ w, (q.den : ℤ) ∣ denProd := by
      intro q hq
      rw [hdenProd_eq]
      exact List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hq_entry_bound : ∀ q ∈ w, q.num.natAbs ≤ bound ∧ q.den ≤ bound := by
      intro q hq
      simp only [w, List.mem_map, List.mem_range] at hq
      obtain ⟨col, _, rfl⟩ := hq
      by_cases hcc : col = c₀
      · simp [hcc, hbound_pos]
      · simp only [beq_eq_false_iff_ne.mpr hcc, Bool.false_eq_true, ↓reduceIte]
        cases hf : st.2.1.find? fun prc => prc.2 == col with
        | none => simp [hbound_pos]
        | some prc =>
          have hmem := List.mem_of_find?_eq_some hf
          have hpr_lt : prc.1 < r := (hinv.pivots_lt prc hmem).1
          have hrow_mem : st.1.getD prc.1 [] ∈ st.1 := by
            rw [List.getD_eq_getElem _ _ (hinv.row_count.symm ▸ hpr_lt)]
            exact List.getElem_mem _
          have hrow_len : (st.1.getD prc.1 []).length = p := hinv.col_count _ hrow_mem
          have hq_mem : (st.1.getD prc.1 []).getD c₀ 0 ∈ st.1.getD prc.1 [] := by
            rw [List.getD_eq_getElem (l := st.1.getD prc.1 []) _ (hrow_len.symm ▸ hc₀_lt)]
            exact List.getElem_mem _
          obtain ⟨hn, hd⟩ := hbound_st.1 _ hrow_mem _ hq_mem
          simpa [Rat.neg_num, Rat.neg_den] using And.intro hn hd
    have hdenProd_le : denProd.natAbs ≤ bound ^ p := by
      rw [hdenProd_eq, ← hw_len]
      have hprod_le : ∀ L : List ℚ, (∀ q ∈ L, q.den ≤ bound) →
          ((L.map fun q => (q.den : ℤ)).prod).natAbs ≤ bound ^ L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons q L ih =>
          simp only [List.map_cons, List.prod_cons, Int.natAbs_mul, Int.natAbs_natCast,
            List.length_cons, pow_succ']
          exact Nat.mul_le_mul (hL q List.mem_cons_self)
            (ih fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact hprod_le w fun q hq => (hq_entry_bound q hq).2
    have hh_cast : ∀ j : Fin p,
        (h.getD j.val 0 : ℚ) = (denProd : ℚ) * ratVecOfList p w j := by
      intro j
      have hjw : j.val < w.length := hw_len.symm ▸ j.isLt
      have hmem : w[j.val] ∈ w := List.getElem_mem hjw
      simp only [ratVecOfList_apply]; dsimp only [h]
      rw [List.getD_eq_getElem _ _ (by simp [hjw]), List.getElem_map,
        List.getD_eq_getElem _ _ hjw]
      obtain ⟨m, hm⟩ := hden_dvd _ hmem
      have hden_ne : ((w[j.val]).den : ℤ) ≠ 0 := by exact_mod_cast (w[j.val]).den_nz
      rw [hm, Int.mul_ediv_cancel_left m hden_ne]
      push_cast
      have hmul := Rat.mul_den_eq_num (w[j.val])
      calc ((w[j.val]).num : ℚ) * (m : ℚ)
          = ((w[j.val]) * ((w[j.val]).den : ℚ)) * (m : ℚ) := by rw [hmul]
        _ = ((w[j.val]).den : ℚ) * (m : ℚ) * (w[j.val]) := by ring
    -- Show `(E * M) *ᵥ w = 0`, hence `M *ᵥ w = 0`, hence `M *ᵥ h = 0`!
    have hEMw : (ratMatOfList r p st.1).mulVec (ratVecOfList p w) = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hi : i.val ∈ st.2.1.map Prod.fst
      · obtain ⟨prc, hprc, hpeq⟩ := List.mem_map.mp hi
        let cpiv : Fin p := ⟨prc.2, (hinv.pivots_lt prc hprc).2⟩
        let c0Fin : Fin p := ⟨c₀, hc₀_lt⟩
        have hcpiv_ne : cpiv ≠ c0Fin := fun h =>
          hc₀_free (List.mem_map.mpr ⟨prc, hprc, congrArg Fin.val h⟩)
        have hterm0 : ∀ col : Fin p, col ≠ cpiv → col ≠ c0Fin →
            ratMatOfList r p st.1 i col * ratVecOfList p w col = 0 := by
          intro col hcol1 hcol2
          by_cases hcol_p : col.val ∈ st.2.1.map Prod.snd
          · obtain ⟨prc', hprc', hpeq'⟩ := List.mem_map.mp hcol_p
            have hu := hinv.pivot_unit prc' hprc' i
            have hcol_eq : (⟨prc'.2, (hinv.pivots_lt prc' hprc').2⟩ : Fin p) = col :=
              Fin.ext hpeq'
            rw [hcol_eq] at hu
            have hne_row : i.val ≠ prc'.1 := by
              intro hrow
              have hsame : prc = prc' := by
                have hnd := List.nodup_iff_injective_getElem.mp hinv.pivots_rows_nd
                obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hprc
                obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hprc'
                have hab := hnd (a₁ := ⟨a, by rw [List.length_map]; exact ha⟩)
                  (a₂ := ⟨b, by rw [List.length_map]; exact hb⟩) (by simpa using hpeq.trans hrow)
                have : a = b := by simpa [Fin.ext_iff] using hab
                subst this; rfl
              subst hsame
              exact hcol1 (Fin.ext hpeq'.symm)
            rw [hu]; simp only [hne_row, ↓reduceIte, zero_mul]
          · have hw0 : ratVecOfList p w col = 0 := by
              simp only [ratVecOfList_apply]; dsimp only [w]
              rw [List.getD_eq_getElem _ _ (by simp [col.isLt]), List.getElem_map,
                List.getElem_range]
              have hne_c0 : (col.val == c₀) = false :=
                beq_eq_false_iff_ne.mpr (fun hv => hcol2 (Fin.ext hv))
              simp only [hne_c0, Bool.false_eq_true, ↓reduceIte]
              have hnone : (st.2.1.find? fun p' => p'.2 == col.val) = none := by
                rw [List.find?_eq_none]
                intro p' hp'
                simp only [beq_iff_eq]
                intro heq; exact hcol_p (List.mem_map.mpr ⟨p', hp', heq⟩)
              rw [hnone]
            rw [hw0, mul_zero]
        have hsum_pair : ∑ col : Fin p, ratMatOfList r p st.1 i col * ratVecOfList p w col =
            ratMatOfList r p st.1 i cpiv * ratVecOfList p w cpiv +
            ratMatOfList r p st.1 i c0Fin * ratVecOfList p w c0Fin := by
          rw [← Finset.sum_subset (s₁ := {cpiv, c0Fin}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hcpiv_ne]
          · intro col _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hterm0 col hnot.1 hnot.2
        rw [hsum_pair]
        have hu_piv : ratMatOfList r p st.1 i cpiv = 1 := by
          have hu := hinv.pivot_unit prc hprc i
          simpa [cpiv, hpeq] using hu
        have hw_c0 : ratVecOfList p w c0Fin = 1 := by
          simp only [ratVecOfList_apply]; dsimp only [w, c0Fin]
          rw [List.getD_eq_getElem _ _ (by simp [hc₀_lt]), List.getElem_map, List.getElem_range]
          simp
        have hw_piv : ratVecOfList p w cpiv = -(ratMatOfList r p st.1 i c0Fin) := by
          simp only [ratVecOfList_apply]; dsimp only [w, cpiv]
          rw [List.getD_eq_getElem _ _
            (by rw [List.length_map, List.length_range]; exact cpiv.isLt),
            List.getElem_map, List.getElem_range]
          have hne_c0 : (prc.2 == c₀) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hcpiv_ne (Fin.ext hv))
          simp only [hne_c0, Bool.false_eq_true, ↓reduceIte]
          have hfind_p : (st.2.1.find? fun p' => p'.2 == prc.2) = some prc := by
            cases hf : st.2.1.find? fun p' => p'.2 == prc.2 with
            | none =>
              exact absurd (beq_self_eq_true prc.2) (List.find?_eq_none.mp hf prc hprc)
            | some prc' =>
              have hmem' := List.mem_of_find?_eq_some hf
              have hfs := List.find?_some hf
              simp only [beq_iff_eq] at hfs
              have hnd := List.nodup_iff_injective_getElem.mp hinv.pivots_cols_nd
              obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hmem'
              obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hprc
              have hab := hnd (a₁ := ⟨a, by rw [List.length_map]; exact ha⟩)
                (a₂ := ⟨b, by rw [List.length_map]; exact hb⟩) (by simpa using hfs)
              have : a = b := by simpa [Fin.ext_iff] using hab
              subst this; rfl
          rw [hfind_p]
          simp only [ratMatOfList_apply]; dsimp only [c0Fin]
          rw [hpeq]
        rw [hu_piv, hw_piv, hw_c0]; ring
      · refine Finset.sum_eq_zero fun col _ => ?_
        by_cases hcol_p : col.val ∈ st.2.1.map Prod.snd
        · obtain ⟨prc, hprc, hpeq⟩ := List.mem_map.mp hcol_p
          have hu := hinv.pivot_unit prc hprc i
          have hcol_eq : (⟨prc.2, (hinv.pivots_lt prc hprc).2⟩ : Fin p) = col := Fin.ext hpeq
          rw [hcol_eq] at hu
          have hne : i.val ≠ prc.1 := fun h => hi (List.mem_map.mpr ⟨prc, hprc, h.symm⟩)
          rw [hu]; simp only [hne, ↓reduceIte, zero_mul]
        · rw [hinv.nonpivot_zero col col.isLt hcol_p i hi, zero_mul]
    have hMw : (ratMatOfList r p D).mulVec (ratVecOfList p w) = 0 := by
      rw [hEM, ← Matrix.mulVec_mulVec] at hEMw
      have hleft := congrArg ((↑E⁻¹ : Matrix (Fin r) (Fin r) ℚ).mulVec) hEMw
      simpa [Matrix.mulVec_mulVec] using hleft
    have hMh : (ratMatOfList r p D).mulVec (fun j => (h.getD j.val 0 : ℚ)) = 0 := by
      have hvec : (fun j : Fin p => (h.getD j.val 0 : ℚ)) = (denProd : ℚ) • ratVecOfList p w := by
        ext j; exact hh_cast j
      rw [hvec, Matrix.mulVec_smul, hMw, smul_zero]
    have hnz : ∃ j : Fin p, h.getD j.val 0 ≠ 0 := by
      refine ⟨⟨c₀, hc₀_lt⟩, ?_⟩
      intro h0
      have hc := hh_cast ⟨c₀, hc₀_lt⟩
      rw [h0, Int.cast_zero] at hc
      have hw1 : ratVecOfList p w ⟨c₀, hc₀_lt⟩ = 1 := by
        simp only [ratVecOfList_apply]; dsimp only [w]
        rw [List.getD_eq_getElem _ _ (by simp [hc₀_lt]), List.getElem_map, List.getElem_range]
        simp
      rw [hw1, mul_one] at hc
      have hdp0 : denProd = 0 := by exact_mod_cast hc.symm
      omega
    have hjb : ∀ j : Fin p, (h.getD j.val 0).natAbs ≤ bound ^ (p + 1) := by
      intro j
      have hjw : j.val < w.length := hw_len.symm ▸ j.isLt
      have hmem : w[j.val] ∈ w := List.getElem_mem hjw
      dsimp only [h]
      rw [List.getD_eq_getElem _ _ (by simp [hjw]), List.getElem_map, Int.natAbs_mul]
      obtain ⟨m, hm⟩ := hden_dvd _ hmem
      have hden_ne : ((w[j.val]).den : ℤ) ≠ 0 := by exact_mod_cast (w[j.val]).den_nz
      rw [hm, Int.mul_ediv_cancel_left m hden_ne]
      have hm_le : m.natAbs ≤ denProd.natAbs := by
        rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ (w[j.val]).pos
      rw [pow_succ']
      exact Nat.mul_le_mul (hq_entry_bound _ hmem).1 (le_trans hm_le hdenProd_le)
    exact ⟨hh_len, hnz, hMh, hjb⟩
  refine ⟨?_, ?_⟩
  · rw [ratNullVec_eq]; dsimp only
    rw [hcl]
    cases hf : (List.range p).find? fun c => !(st.2.1.any fun prc => prc.2 == c) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro v hv hMv
      have hall : ∀ col : Fin p, col.val ∈ st.2.1.map Prod.snd := by
        intro col
        have h := List.find?_eq_none.mp hf col.val (List.mem_range.mpr col.isLt)
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨prc, hprc, hpeq⟩ := h
        exact List.mem_map.mpr ⟨prc, hprc, hpeq⟩
      have hEMv : (ratMatOfList r p st.1).mulVec v = 0 := by
        rw [hEM, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
      apply hv
      ext col
      obtain ⟨prc, hprc, hpeq⟩ := List.mem_map.mp (hall col)
      let i : Fin r := ⟨prc.1, (hinv.pivots_lt prc hprc).1⟩
      have hi_eq := congrFun hEMv i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi_eq
      rw [Finset.sum_eq_single col] at hi_eq
      · have hu := hinv.pivot_unit prc hprc i
        have hcol_eq : (⟨prc.2, (hinv.pivots_lt prc hprc).2⟩ : Fin p) = col := Fin.ext hpeq
        rw [hcol_eq] at hu
        simpa [i, hu] using hi_eq
      · intro col' _ hne'
        obtain ⟨prc', hprc', hpeq'⟩ := List.mem_map.mp (hall col')
        have hu := hinv.pivot_unit prc' hprc' i
        have hcol_eq' : (⟨prc'.2, (hinv.pivots_lt prc' hprc').2⟩ : Fin p) = col' := Fin.ext hpeq'
        rw [hcol_eq'] at hu
        have hrow_ne : i.val ≠ prc'.1 := by
          intro hr
          have hnd := List.nodup_iff_injective_getElem.mp hinv.pivots_rows_nd
          obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hprc
          obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hprc'
          have hab := hnd (a₁ := ⟨a, by rw [List.length_map]; exact ha⟩)
            (a₂ := ⟨b, by rw [List.length_map]; exact hb⟩) (by simpa [i] using hr)
          have : a = b := by simpa [Fin.ext_iff] using hab
          subst this
          exact hne' (Fin.ext (hpeq'.symm.trans hpeq))
        rw [hu]; simp only [hrow_ne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ col) h
    | some c₀ =>
      simp only [Option.isSome_some, iff_true]
      obtain ⟨_, ⟨j₀, hj₀⟩, hMh, _⟩ := hsome_spec c₀ hf
      refine ⟨fun j => ((((List.range p).map fun col =>
          if col == c₀ then (1 : ℚ)
          else
            match st.2.1.find? fun prc => prc.2 == col with
            | some (pr, _) => -((st.1.getD pr []).getD c₀ 0)
            | none => 0).map fun q =>
              q.num * (((List.range p).map fun col =>
                if col == c₀ then (1 : ℚ)
                else
                  match st.2.1.find? fun prc => prc.2 == col with
                  | some (pr, _) => -((st.1.getD pr []).getD c₀ 0)
                  | none => 0).foldl (fun acc q => acc * (q.den : ℤ)) 1 / (q.den : ℤ))).getD
          j.val 0 : ℚ), ?_, hMh⟩
      intro h0
      have h0j := congrFun h0 j₀
      simp only [Pi.zero_apply] at h0j
      exact hj₀ (by exact_mod_cast h0j)
  · intro h hh
    rw [ratNullVec_eq] at hh; dsimp only at hh
    rw [hcl] at hh
    cases hf : (List.range p).find? fun c => !(st.2.1.any fun prc => prc.2 == c) with
    | none => simp [hf] at hh
    | some c₀ =>
      simp only [hf, Option.some.injEq] at hh
      subst hh
      exact hsome_spec c₀ hf

end

end Papers.arxiv_2312_01804

