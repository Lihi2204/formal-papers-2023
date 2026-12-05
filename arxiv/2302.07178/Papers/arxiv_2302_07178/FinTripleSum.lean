module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07178.RepCoboundary

/-!
# Alternating Triple-Deletion Sum Identity

This module establishes the signed triple-deletion cancellation identity `triple_outer_inner_eq`
used in the proof that the pre-Lie representation coboundary operator squares to zero.

## Main declarations

- `Papers.arxiv_2302_07178.triple_outer_inner_eq`.

## Source correspondence

- `main.tex`, Section 4.1 (`lines 906–925`):
  - Combinatorial face-deletion identity supporting `∂_{π + ρ + μ}^2 = 0`:
    `triple_outer_inner_eq`.
-/

public section

namespace Papers.arxiv_2302_07178

section TripleSum
variable {g : Type*}

private lemma negOne_pow_succAbove {n : ℕ} (p : Fin (n + 1)) (k : Fin n) :
    (-1 : ℤ) ^ (k : ℕ) =
      (if p < p.succAbove k then (-1 : ℤ) else 1) * (-1 : ℤ) ^ (p.succAbove k : ℕ) := by
  by_cases h : k.castSucc < p
  · have hs := Fin.succAbove_of_castSucc_lt p k h
    have hnot : ¬p < p.succAbove k := not_lt.mpr (hs ▸ h.le)
    simp only [hnot, ↓reduceIte]
    rw [one_mul, hs, Fin.val_castSucc]
  · have hge : p ≤ k.castSucc := not_lt.mp h
    have hs := Fin.succAbove_of_le_castSucc p k hge
    have hlt : p < p.succAbove k := hs ▸ lt_of_le_of_lt hge Fin.castSucc_lt_succ
    simp only [hlt, ↓reduceIte]
    rw [hs, Fin.val_succ, pow_succ]
    ring

private lemma neg_ite_negOne_of_ne {α : Type*} [LinearOrder α] {a b : α} (hne : a ≠ b) :
    (if a < b then (-1 : ℤ) else 1) = -(if b < a then (-1 : ℤ) else 1) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [hab, ↓reduceIte, not_lt.mpr hab.le]
  · exact absurd rfl hne
  · simp only [not_lt.mpr hba.le, ↓reduceIte, hba, neg_neg]

/-- Signed triple-deletion cancellation identity for ordered index triples. -/
lemma triple_outer_inner_eq {p' : ℕ} {M : Type*} [AddCommGroup M]
    (H : Fin (p' + 3) → Fin (p' + 3) → Fin (p' + 3) → (Fin p' → g) → M)
    (xs : Fin (p' + 3) → g) :
    (∑ i : Fin (p' + 3), ∑ a : Fin (p' + 2), ∑ b : Fin (p' + 2),
      if hab : a < b then
        (-1 : ℤ) ^ ((i : ℕ) + (a : ℕ) + (b : ℕ)) •
          H i (Fin.succAbove i a) (Fin.succAbove i b)
            (removeTwo (fun m ↦ xs (Fin.succAbove i m)) a b hab)
      else 0) +
    (∑ u : Fin (p' + 3), ∑ v : Fin (p' + 3),
      if huv : u < v then
        ∑ r : Fin (p' + 1),
          (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ) + (r : ℕ) + 1) •
            H (removeTwoIdx u v huv r) u v
              (fun m ↦ (removeTwo xs u v huv) (Fin.succAbove r m))
      else 0) = 0 := by
  let T := {t : Fin (p' + 3) × Fin (p' + 3) × Fin (p' + 3) //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2}
  let rem3 : T → (Fin p' → g) := fun ⟨⟨i, u, v⟩, hiuv⟩ ↦
    xs ∘ (removeTwoIdx u v hiuv.2.2) ∘
      (Fin.succAbove ((Finset.univ.filter (fun r : Fin (p' + 1) ↦
        removeTwoIdx u v hiuv.2.2 r = i)).toList.headD 0))
  have hrem_eq : ∀ (i : Fin (p' + 3)) (a b : Fin (p' + 2)) (hab : a < b),
      let u := i.succAbove a; let v := i.succAbove b
      have huv : u < v := (Fin.strictMono_succAbove i) hab
      ∀ (r : Fin (p' + 1)) (hr : removeTwoIdx u v huv r = i),
        removeTwo (fun m ↦ xs (i.succAbove m)) a b hab =
          fun m ↦ (removeTwo xs u v huv) (r.succAbove m) := by
    intro i a b hab u v huv r hr
    let f₁ : Fin p' → Fin (p' + 3) := fun m ↦ i.succAbove (removeTwoIdx a b hab m)
    let f₂ : Fin p' → Fin (p' + 3) := fun m ↦ removeTwoIdx u v huv (r.succAbove m)
    have hf₁ : StrictMono f₁ :=
      (Fin.strictMono_succAbove i).comp (removeTwoIdx_strictMono a b hab)
    have hf₂ : StrictMono f₂ :=
      (removeTwoIdx_strictMono u v huv).comp (Fin.strictMono_succAbove r)
    have hrng : Set.range f₁ = Set.range f₂ := by
      ext x; simp only [f₁, f₂, Set.mem_range]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · have hne_i : x ≠ i := hm ▸ Fin.succAbove_ne i _
        have hne_ab :=
          Set.mem_ofPred_eq.mp ((Set.ext_iff.mp (range_removeTwoIdx a b hab) _).mp ⟨m, rfl⟩)
        have hne_u : x ≠ u := fun hxu ↦ hne_ab.1 (Fin.succAbove_right_injective (hm.trans hxu))
        have hne_v : x ≠ v := fun hxv ↦ hne_ab.2 (Fin.succAbove_right_injective (hm.trans hxv))
        obtain ⟨q, hq⟩ := (Set.ext_iff.mp (range_removeTwoIdx u v huv) x).mpr
          (Set.mem_ofPred_eq.mpr ⟨hne_u, hne_v⟩)
        have hqr : q ≠ r := fun hqr ↦ hne_i (hq.symm.trans (hqr ▸ hr))
        exact ⟨predAboveOfNe r q hqr, by rw [succAbove_predAboveOfNe hqr, hq]⟩
      · obtain ⟨hne_u, hne_v⟩ :=
          Set.mem_ofPred_eq.mp ((Set.ext_iff.mp (range_removeTwoIdx u v huv) x).mp
            ⟨r.succAbove m, hm⟩)
        have hne_i : x ≠ i := fun hxi ↦
          Fin.succAbove_ne r m
            ((removeTwoIdx_strictMono u v huv).injective (hm.trans (hxi.trans hr.symm)))
        have hne_a : predAboveOfNe i x hne_i ≠ a :=
          fun h ↦ hne_u (by rw [← succAbove_predAboveOfNe hne_i, h])
        have hne_b : predAboveOfNe i x hne_i ≠ b :=
          fun h ↦ hne_v (by rw [← succAbove_predAboveOfNe hne_i, h])
        obtain ⟨m', hm'⟩ := (Set.ext_iff.mp (range_removeTwoIdx a b hab) _).mpr
          (Set.mem_ofPred_eq.mpr ⟨hne_a, hne_b⟩)
        exact ⟨m', by rw [hm', succAbove_predAboveOfNe hne_i]⟩
    ext m; exact congrArg xs (congrFun ((hf₁.range_inj_of_wellFoundedLT hf₂).mp hrng) m)
  have hsum1 :
      (∑ i : Fin (p' + 3), ∑ a : Fin (p' + 2), ∑ b : Fin (p' + 2),
        if hab : a < b then
          (-1 : ℤ) ^ ((i : ℕ) + (a : ℕ) + (b : ℕ)) •
            H i (Fin.succAbove i a) (Fin.succAbove i b)
              (removeTwo (fun m ↦ xs (Fin.succAbove i m)) a b hab)
        else 0) =
      ∑ t : T,
        ((if t.1.1 < t.1.2.1 then (-1 : ℤ) else 1) *
          (if t.1.1 < t.1.2.2 then (-1 : ℤ) else 1) *
          (-1 : ℤ) ^ ((t.1.1 : ℕ) + (t.1.2.1 : ℕ) + (t.1.2.2 : ℕ))) •
          H t.1.1 t.1.2.1 t.1.2.2 (rem3 t) := by
    simp_rw [sum_lt_dite_eq_subtype]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij
      (fun x ↦ (⟨(x.1, x.1.succAbove x.2.1.1, x.1.succAbove x.2.1.2),
        ⟨(Fin.succAbove_ne _ _).symm, (Fin.succAbove_ne _ _).symm,
          (Fin.strictMono_succAbove x.1) x.2.2⟩⟩ : T))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ by
        have h' := Subtype.ext_iff.mp h
        dsimp only at h'
        obtain ⟨hi, huv⟩ := Prod.mk.inj h'
        obtain ⟨hu, hv⟩ := Prod.mk.inj huv
        have ha : x₁.2.1.1 = x₂.2.1.1 := Fin.succAbove_right_injective (by rw [hi] at hu; exact hu)
        have hb : x₁.2.1.2 = x₂.2.1.2 := Fin.succAbove_right_injective (by rw [hi] at hv; exact hv)
        exact Sigma.ext hi (heq_of_eq (Subtype.ext (Prod.ext ha hb))))
      (fun ⟨⟨i, u, v⟩, hiu, hiv, huv⟩ _ ↦
        ⟨⟨i, ⟨(predAboveOfNe i u hiu.symm, predAboveOfNe i v hiv.symm),
          (predAboveOfNe_lt_iff hiu.symm hiv.symm).mpr huv⟩⟩, Finset.mem_univ _,
          Subtype.ext (Prod.ext rfl (Prod.ext (succAbove_predAboveOfNe hiu.symm)
            (succAbove_predAboveOfNe hiv.symm)))⟩)
      (fun x _ ↦ ?_)
    have hab : x.2.1.1 < x.2.1.2 := x.2.2
    obtain ⟨r, hr⟩ := (Set.ext_iff.mp (range_removeTwoIdx (x.1.succAbove x.2.1.1)
      (x.1.succAbove x.2.1.2) ((Fin.strictMono_succAbove x.1) hab)) x.1).mpr
      (Set.mem_ofPred_eq.mpr ⟨(Fin.succAbove_ne _ _).symm, (Fin.succAbove_ne _ _).symm⟩)
    have hfilt : (Finset.univ.filter fun q : Fin (p' + 1) ↦
        removeTwoIdx (x.1.succAbove x.2.1.1) (x.1.succAbove x.2.1.2)
          ((Fin.strictMono_succAbove x.1) hab) q = x.1) = {r} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hq ↦ (removeTwoIdx_strictMono _ _ _).injective (hq.trans hr.symm),
        fun h ↦ h ▸ hr⟩
    have hrem : removeTwo (fun m ↦ xs (x.1.succAbove m)) x.2.1.1 x.2.1.2 hab =
        rem3 ⟨(x.1, x.1.succAbove x.2.1.1, x.1.succAbove x.2.1.2),
          ⟨(Fin.succAbove_ne _ _).symm, (Fin.succAbove_ne _ _).symm,
            (Fin.strictMono_succAbove x.1) hab⟩⟩ := by
      rw [hrem_eq x.1 x.2.1.1 x.2.1.2 hab r hr]
      dsimp only [rem3]
      rw [hfilt]
      ext m; simp [removeTwo_apply, removeTwoIdx_apply]
    rw [hrem]; congr 1
    simp only [pow_add]
    rw [negOne_pow_succAbove x.1 x.2.1.1, negOne_pow_succAbove x.1 x.2.1.2]
    ring
  have hsum2 :
      (∑ u : Fin (p' + 3), ∑ v : Fin (p' + 3),
        if huv : u < v then
          ∑ r : Fin (p' + 1),
            (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ) + (r : ℕ) + 1) •
              H (removeTwoIdx u v huv r) u v
                (fun m ↦ (removeTwo xs u v huv) (Fin.succAbove r m))
        else 0) =
      ∑ t : T,
        (-((if t.1.1 < t.1.2.1 then (-1 : ℤ) else 1) *
          (if t.1.1 < t.1.2.2 then (-1 : ℤ) else 1) *
          (-1 : ℤ) ^ ((t.1.1 : ℕ) + (t.1.2.1 : ℕ) + (t.1.2.2 : ℕ)))) •
          H t.1.1 t.1.2.1 t.1.2.2 (rem3 t) := by
    rw [sum_lt_dite_eq_subtype, Finset.sum_sigma']
    refine Finset.sum_nbij
      (fun y ↦ (⟨(removeTwoIdx y.1.1.1 y.1.1.2 y.1.2 y.2, y.1.1.1, y.1.1.2),
        ⟨(Set.mem_ofPred_eq.mp ((Set.ext_iff.mp
            (range_removeTwoIdx y.1.1.1 y.1.1.2 y.1.2) _).mp ⟨y.2, rfl⟩)).1,
         (Set.mem_ofPred_eq.mp ((Set.ext_iff.mp
            (range_removeTwoIdx y.1.1.1 y.1.1.2 y.1.2) _).mp ⟨y.2, rfl⟩)).2,
         y.1.2⟩⟩ : T))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ _ y₂ _ h ↦ by
        rcases y₁ with ⟨⟨⟨u₁, v₁⟩, hv₁⟩, r₁⟩; rcases y₂ with ⟨⟨⟨u₂, v₂⟩, hv₂⟩, r₂⟩
        have h' := Subtype.ext_iff.mp h
        dsimp only at h'
        obtain ⟨hi, huv⟩ := Prod.mk.inj h'
        obtain ⟨hu, hv⟩ := Prod.mk.inj huv
        subst hu; subst hv
        have hr : r₁ = r₂ := (removeTwoIdx_strictMono u₁ v₁ hv₁).injective hi
        subst hr; rfl)
      (fun ⟨⟨i, u, v⟩, hiu, hiv, huv⟩ _ ↦ by
        obtain ⟨r, hr⟩ := (Set.ext_iff.mp (range_removeTwoIdx u v huv) i).mpr
          (Set.mem_ofPred_eq.mpr ⟨hiu, hiv⟩)
        exact ⟨⟨⟨(u, v), huv⟩, r⟩, Finset.mem_univ _, Subtype.ext (Prod.ext hr rfl)⟩)
      (fun y _ ↦ ?_)
    have huv : y.1.1.1 < y.1.1.2 := y.1.2
    let i := removeTwoIdx y.1.1.1 y.1.1.2 huv y.2
    have hi_ne := Set.mem_ofPred_eq.mp ((Set.ext_iff.mp
      (range_removeTwoIdx y.1.1.1 y.1.1.2 huv) _).mp ⟨y.2, rfl⟩)
    have hfilt : (Finset.univ.filter fun q : Fin (p' + 1) ↦
        removeTwoIdx y.1.1.1 y.1.1.2 huv q = i) = {y.2} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hq ↦ (removeTwoIdx_strictMono y.1.1.1 y.1.1.2 huv).injective hq,
        fun h ↦ h ▸ rfl⟩
    have hrem : (fun m ↦ (removeTwo xs y.1.1.1 y.1.1.2 huv) (y.2.succAbove m)) =
        rem3 ⟨(i, y.1.1.1, y.1.1.2), ⟨hi_ne.1, hi_ne.2, huv⟩⟩ := by
      dsimp only [rem3]
      rw [hfilt]
      ext m; simp [removeTwo_apply, removeTwoIdx_apply]
    rw [hrem]; congr 1
    let v' : Fin (p' + 2) := ⟨(y.1.1.2 : ℕ) - 1, by omega⟩
    have hv' : y.1.1.1.succAbove v' = y.1.1.2 := by
      have hle : y.1.1.1 ≤ v'.castSucc := by
        rw [Fin.le_def]; change (y.1.1.1 : ℕ) ≤ (y.1.1.2 : ℕ) - 1
        have := Fin.lt_def.mp huv; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      ext; simp [v']; have := Fin.lt_def.mp huv; omega
    have hiu : (if i < y.1.1.1 then (-1 : ℤ) else 1) =
        -(if y.1.1.1 < y.1.1.1.succAbove (v'.succAbove y.2) then (-1 : ℤ) else 1) :=
      neg_ite_negOne_of_ne hi_ne.1
    have hiv : (if i < y.1.1.2 then (-1 : ℤ) else 1) =
        -(if v' < v'.succAbove y.2 then (-1 : ℤ) else 1) := by
      have hiff : i < y.1.1.2 ↔ v'.succAbove y.2 < v' := by
        dsimp only [i, removeTwoIdx_apply]
        change y.1.1.1.succAbove (v'.succAbove y.2) < y.1.1.2 ↔ v'.succAbove y.2 < v'
        rw [← hv', (Fin.strictMono_succAbove y.1.1.1).lt_iff_lt]
      have hne' : v'.succAbove y.2 ≠ v' := Fin.succAbove_ne v' y.2
      rw [if_congr hiff rfl rfl]
      exact neg_ite_negOne_of_ne hne'
    change (-1 : ℤ) ^ ((y.1.1.1 : ℕ) + (y.1.1.2 : ℕ) + (y.2 : ℕ) + 1) =
      -((if i < y.1.1.1 then (-1 : ℤ) else 1) * (if i < y.1.1.2 then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ ((i : ℕ) + (y.1.1.1 : ℕ) + (y.1.1.2 : ℕ)))
    rw [hiu, hiv]
    dsimp only [i, removeTwoIdx_apply]
    simp only [pow_add, pow_one]
    rw [negOne_pow_succAbove v' y.2, negOne_pow_succAbove y.1.1.1 (v'.succAbove y.2)]
    ring
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [← add_smul, add_neg_cancel, zero_smul]

end TripleSum

end Papers.arxiv_2302_07178
