module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Elif Tan,
   "Generalized Pell graphs", arXiv:2307.13317 (v2), https://arxiv.org/abs/2307.13317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2307_13317.CenterOddTools

/-!
# Center of Generalized Pell Graphs $\Pi_{n,k}$ for Odd $k$ and Odd $n$

This module establishes the odd-$k$, odd-$n$ case of **Theorem 4.2** (`thm:center`,
`main.tex:588-603`) from `arXiv:2307.13317v2`:
$C(\Pi_{n,k}) = \Psi_n((k - 1)/2, (k + 1)/2)$ and $|C(\Pi_{n,k})| = 2^{(n - 1)/2}$.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 6. Odd $k$, Odd $n$: $C(\Pi_{n,k}) = \Psi_n((k-1)/2, (k+1)/2)$ and Cardinality -/

private theorem two_mul_count_psiList {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, Odd l.length → (∀ x ∈ l, x = a ∨ x = b) →
      (∀ i (hi : i < l.length), i % 2 = 0 → l[i]'hi = a) →
      2 * l.count a = l.length + 2 * maxDisjoint a l + 1
  | [], hodd, _, _ => by rcases hodd with ⟨r, hr⟩; simp at hr
  | [x], _, _, heven => by
    have hx : x = a := heven 0 (by simp) (by simp)
    subst hx; simp
  | x :: y :: t, hodd, hmem, heven => by
    have hx : x = a := heven 0 (by simp) (by simp)
    subst hx
    have htodd : Odd t.length := by rcases hodd with ⟨r, hr⟩; simp at hr; exact ⟨r - 1, by omega⟩
    have hih := two_mul_count_psiList hab htodd
      (fun z hz => hmem z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
      (fun i hi he => by
        have := heven (i + 2) (by simp; omega) (by omega)
        simpa only [List.getElem_cons_succ] using this)
    rcases hmem y (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
    · rw [maxDisjoint_cons_cons, List.count_cons_self, List.count_cons_self]
      simp only [and_self, ↓reduceIte, List.length_cons]; omega
    · rw [maxDisjoint_cons_cons, List.count_cons_self, List.count_cons_of_ne hab.symm]
      simp only [hab.symm, and_false, ↓reduceIte, maxDisjoint_cons_of_ne hab.symm,
        List.length_cons]; omega

/-- **Theorem 4.2 (Odd $k$, odd $n$, center set)** (`thm:center`, `main.tex:594`):
For odd $n \ge 2$ and odd $k \ge 2$,
$C(\Pi_{n,k}) = \Psi_n((k - 1)/2, (k + 1)/2)$. -/
theorem center_kPellGraph_odd_odd {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hko : Odd k)
    (hno : Odd n) :
    (kPellGraph n k).center = psiSet n k ((k - 1) / 2) ((k + 1) / 2) := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  have hab_nat : (k - 1) / 2 ≠ (k + 1) / 2 := by rcases hko with ⟨r, rfl⟩; omega
  let aF : Fin (k + 1) := ⟨(k - 1) / 2, by omega⟩
  let bF : Fin (k + 1) := ⟨(k + 1) / 2, by omega⟩
  have hab : aF ≠ bF := by intro h; have := congrArg Fin.val h; dsimp [aF, bF] at this; omega
  ext t
  rw [mem_psiSet_iff_even_eq_a hno hab_nat]
  constructor
  · intro ht
    by_contra hnot
    by_cases hkmem : ∃ i : Fin n, (t.1 i).val = k
    · exact not_mem_center_of_mem_k_odd (by omega) hk hko hkmem ht
    · push Not at hkmem
      have hnok : ∀ i : Fin n, (t.1 i).val < k := fun i => by
        have := (t.1 i).isLt; have := hkmem i; omega
      by_cases hbad : ∃ i : Fin n,
          (t.1 i).val + 2 ≤ (k - 1) / 2 ∨ (k + 1) / 2 + 1 ≤ (t.1 i).val
      · exact not_mem_center_odd_of_bad_letter (by omega) hk hko hnok hbad ht
      · push Not at hbad
        have hcab : ∀ x ∈ List.ofFn t.1,
            x.val = (k - 3) / 2 ∨ x.val = (k - 1) / 2 ∨ x.val = (k + 1) / 2 := fun x hx => by
          rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
          have := hbad i; have := hnok i; rcases hko with ⟨r, rfl⟩; omega
        by_cases hcmem : ∃ i : Fin n, (t.1 i).val = (k - 3) / 2
        · rcases hcmem with ⟨i₀, hi₀⟩
          have hnotpn : ¬ PairNormal k (List.ofFn t.1) := fun hp =>
            pairNormal_implies_no_c hk3 hko hp (t.1 i₀)
              (by rw [List.mem_ofFn]; exact ⟨i₀, rfl⟩) hi₀
          let w := kPellStringOfList (pairWitness k hk3 (List.ofFn t.1))
            (by rw [length_pairWitness hk3, List.length_ofFn])
            (isKPellList_pairWitness hk3 (List.ofFn t.1))
          have hgt := (kPellListDist_pairWitness hk3 hko hcab).2 hnotpn
          rw [List.length_ofFn] at hgt
          have hdist : (kPellGraph n k).dist t w =
              kPellListDist k (List.ofFn t.1) (pairWitness k hk3 (List.ofFn t.1)) := by
            rw [dist_kPellGraph_eq_kPellListDist hk, ofFn_kPellStringOfList]
          exact not_mem_center_of_exists_dist_gt (by omega) hk ⟨w, by omega⟩ ht
        · push Not at hcmem
          have hmemab : ∀ i : Fin n, (t.1 i).val = (k - 1) / 2 ∨ (t.1 i).val = (k + 1) / 2 :=
            fun i => by
              have h := hcab (t.1 i) (by rw [List.mem_ofFn]; exact ⟨i, rfl⟩)
              rcases h with h | h | h
              · exact (hcmem i h).elim
              · exact Or.inl h
              · exact Or.inr h
          have hevenb : ∃ i : Fin n, i.val % 2 = 0 ∧ (t.1 i).val = (k + 1) / 2 := by
            push Not at hnot
            obtain ⟨i, hi_ev, hi_ne⟩ := hnot hmemab
            exact ⟨i, hi_ev, (hmemab i).resolve_left hi_ne⟩
          rcases hevenb with ⟨i₀, hi₀_ev, hi₀_b⟩
          let l := List.ofFn t.1
          have hllen : l.length = n := List.length_ofFn
          have hsplit := list_split_at l (i := i₀.val) (by omega)
          let pref := l.take i₀.val
          let suff := l.drop (i₀.val + 1)
          have hli0 : l[i₀.val]'(by omega) = bF := Fin.ext (by simp [l, hi₀_b, bF])
          have hsp : l = pref ++ bF :: suff := by rwa [hli0] at hsplit
          have hpref_len : pref.length = i₀.val := by simp [pref, hllen]
          have hsuff_len : suff.length = n - 1 - i₀.val := by simp [suff, hllen]; omega
          have hpref_ev : pref.length % 2 = 0 := by omega
          have hsuff_ev : suff.length % 2 = 0 := by rcases hno with ⟨m, rfl⟩; omega
          have hbd1 := two_mul_count_le_length_add_two_mul_maxDisjoint aF pref
          have hbd2 := two_mul_count_le_length_add_two_mul_maxDisjoint aF suff
          have hcnt : l.count aF = pref.count aF + suff.count aF := by
            rw [hsp, List.count_append, List.count_cons_of_ne hab.symm]
          have hmd : maxDisjoint aF l = maxDisjoint aF pref + maxDisjoint aF suff := by
            rw [hsp]; exact maxDisjoint_append_of_ne hab.symm pref suff
          have hu : IsKPellList k l := (isKPellWord_iff t.1).mp t.2
          let w := kPellStringOfList (oddRadiusWitness k hk l)
            (by rw [length_oddRadiusWitness hk hu, hllen])
            (isKPellList_oddRadiusWitness hk hko hu)
          have hid : kPellListDist k l (oddRadiusWitness k hk l) + l.count aF =
              n * ((k + 1) / 2) + kkCount k l * (k - 2) + maxDisjoint aF l := by
            have := kPellListDist_oddRadiusWitness hk hko hu
            rwa [hllen] at this
          have hdist : (kPellGraph n k).dist t w = kPellListDist k l (oddRadiusWitness k hk l) := by
            rw [dist_kPellGraph_eq_kPellListDist hk, ofFn_kPellStringOfList]
          have hgt : k * n / 2 < (kPellGraph n k).dist t w := by
            rw [hdist]
            rcases hko with ⟨r, rfl⟩; rcases hno with ⟨m, rfl⟩
            have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
            have hkn : (2 * r + 1) * (2 * m + 1) = 2 * (2 * r * m + r + m) + 1 := by ring
            have hdiv : (2 * r + 1) * (2 * m + 1) / 2 = 2 * r * m + r + m := by rw [hkn]; omega
            have hnr : (2 * m + 1) * (r + 1) = 2 * r * m + r + 2 * m + 1 := by ring
            rw [hhalf, hnr] at hid; rw [hdiv]; omega
          exact not_mem_center_of_exists_dist_gt (by omega) hk ⟨w, hgt⟩ ht
  · rintro ⟨hmemab, heven⟩
    rw [mem_center_kPellGraph_iff (by omega) hk]
    let l := List.ofFn t.1
    have hllen : l.length = n := List.length_ofFn
    have hmeml : ∀ x ∈ l, x = aF ∨ x = bF := fun x hx => by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
      rcases hmemab i with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    have hcnt_sum : l.count aF + l.count bF = n := by
      suffices ∀ xs : List (Fin (k + 1)), (∀ x ∈ xs, x = aF ∨ x = bF) →
          xs.count aF + xs.count bF = xs.length by rw [← hllen]; exact this l hmeml
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hih := ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
        rcases hxs x List.mem_cons_self with rfl | rfl
        · rw [List.count_cons_self, List.count_cons_of_ne hab, List.length_cons]; omega
        · rw [List.count_cons_of_ne hab.symm, List.count_cons_self, List.length_cons]; omega
    have hpsi := two_mul_count_psiList hab (by rw [hllen]; exact hno) hmeml (fun i hi he => by
      rw [hllen] at hi; exact Fin.ext (by simpa [l] using heven ⟨i, hi⟩ he))
    rw [hllen] at hpsi
    intro u
    rw [dist_kPellGraph_eq_kPellListDist hk]
    change kPellListDist k l (List.ofFn u.1) ≤ k * n / 2
    have hbd := kPellListDist_le_of_mem_ab hk hko (t := l) (u := List.ofFn u.1)
      (by simp [l]) ((isKPellWord_iff u.1).mp u.2)
      (fun x hx => by rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact hmemab i)
    rcases hko with ⟨r, rfl⟩; rcases hno with ⟨m, rfl⟩
    have ha : (2 * r + 1 - 1) / 2 = r := by omega
    have hb : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    have hkn : (2 * r + 1) * (2 * m + 1) = 2 * (2 * r * m + r + m) + 1 := by ring
    have hdiv : (2 * r + 1) * (2 * m + 1) / 2 = 2 * r * m + r + m := by rw [hkn]; omega
    have hrhs : 2 * (l.count aF * r + l.count bF * (r + 1) + maxDisjoint aF l) =
        2 * (2 * r * m + r + m) := by
      have h1 : 2 * (l.count aF * r + l.count bF * (r + 1) + maxDisjoint aF l) =
          2 * (l.count aF + l.count bF) * r + 2 * l.count bF + 2 * maxDisjoint aF l := by ring
      rw [h1, hcnt_sum]
      have h3 : 2 * l.count bF + 2 * maxDisjoint aF l = 2 * m := by omega
      linarith
    have hbd' : kPellListDist (2 * r + 1) l (List.ofFn u.1) ≤
        l.count aF * r + l.count bF * (r + 1) + maxDisjoint aF l := by
      simpa [aF, bF, ha, hb] using hbd
    rw [hdiv]; omega

/-- **Theorem 4.2 (Odd $k$, odd $n$, cardinality)** (`thm:center`, `main.tex:600`):
If $n \ge 2$ is odd and $k \ge 2$ is odd, then $|C(\Pi_{n,k})| = 2^{(n - 1)/2}$. -/
theorem ncard_center_kPellGraph_odd_odd {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hko : Odd k)
    (hno : Odd n) :
    (kPellGraph n k).center.ncard = 2 ^ ((n - 1) / 2) := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  have hab : (k - 1) / 2 ≠ (k + 1) / 2 := by rcases hko with ⟨r, rfl⟩; omega
  rw [center_kPellGraph_odd_odd hn hk hko hno, ← Nat.card_coe_set_eq]
  let e : psiSet n k ((k - 1) / 2) ((k + 1) / 2) ≃ (Fin ((n - 1) / 2) → Bool) :=
    { toFun := fun t j =>
        decide ((t.1.1 ⟨2 * j.val + 1, by rcases hno with ⟨m, rfl⟩; omega⟩).val = (k + 1) / 2)
      invFun := fun f =>
        ⟨⟨fun i =>
          if h : i.val % 2 = 0 then ⟨(k - 1) / 2, by omega⟩
          else if f ⟨i.val / 2, by rcases hno with ⟨m, rfl⟩; omega⟩ then ⟨(k + 1) / 2, by omega⟩
          else ⟨(k - 1) / 2, by omega⟩,
          (isKPellWord_iff _).mpr (isKPellList_of_forall_lt fun x hx => by
            rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
            by_cases he : i.val % 2 = 0
            · simp only [he, ↓reduceDIte]; omega
            · simp only [he, ↓reduceDIte]
              cases f ⟨i.val / 2, by rcases hno with ⟨m, rfl⟩; omega⟩ <;> simp <;> omega)⟩,
          (mem_psiSet_iff_even_eq_a hno hab).mpr ⟨fun i => by dsimp only; split_ifs <;> simp,
            fun i hi => by simp [hi]⟩⟩
      left_inv := fun t => by
        have ht := (mem_psiSet_iff_even_eq_a hno hab).mp t.2
        apply Subtype.ext; apply Subtype.ext; funext i; apply Fin.ext
        dsimp only
        by_cases he : i.val % 2 = 0
        · simp only [he, ↓reduceDIte]; exact (ht.2 i he).symm
        · simp only [he, ↓reduceDIte]
          have hieq : (⟨2 * (i.val / 2) + 1, by rcases hno with ⟨m, rfl⟩; omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp only; omega)
          simp only [hieq]
          rcases ht.1 i with h | h <;> simp [h, hab]
      right_inv := fun f => by
        funext j
        have hodd : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (⟨(2 * j.val + 1) / 2, by rcases hno with ⟨m, rfl⟩; omega⟩ :
            Fin ((n - 1) / 2)) = j := Fin.ext (by dsimp only; omega)
        dsimp only; simp only [hodd, ↓reduceDIte, hdiv]
        cases f j <;> simp [hab] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

end Papers.arxiv_2307_13317
