module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04363.Defs
public import Papers.arxiv_2305_04363.LocalCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: `Ω(log* n)` Locality Lower Bound for Majority

Formalizes Appendix A (`sec:majority-log-star`, `random.tex:1175`) of *"Sampling and Certifying
Symmetric Functions"* (`arXiv:2305.04363`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2305_04363.logStarTower`: the tower sequence `B(c, ℓ)` from `random.tex:1221`.

## Main results

* `Papers.arxiv_2305_04363.majority_locality_tower_bound`: for odd `n`, `c ≥ 2`, and
  `2 ^ logStarTower c c ≤ (n - 1) / 2`, no `c`-local function `f : {0, 1}^m → {0, 1}^n` has
  image `Maj_n⁻¹(1)`.
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Finset

/-- Tower sequence `B(c, ℓ)` from Appendix A (`random.tex:1221`):
`B(c, 0) = 1` and `B(c, ℓ + 1) = 2 ^ B(c, ℓ) * (2 * c ^ 2 * (c + 1))`. -/
def logStarTower (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => 2 ^ logStarTower c ℓ * (2 * c ^ 2 * (c + 1))

private theorem logStarTower_pos (c : ℕ) (hc : 1 ≤ c) : ∀ ℓ, 0 < logStarTower c ℓ
  | 0 => by simp [logStarTower]
  | ℓ + 1 => by
    simp only [logStarTower]
    have h1 : 0 < 2 ^ logStarTower c ℓ := by positivity
    have h2 : 0 < 2 * c ^ 2 * (c + 1) := by positivity
    exact Nat.mul_pos h1 h2

private theorem logStarTower_mono (c : ℕ) (hc : 1 ≤ c) : Monotone (logStarTower c) := by
  refine monotone_nat_of_le_succ fun ℓ => ?_
  simp only [logStarTower]
  have h1 : logStarTower c ℓ ≤ 2 ^ logStarTower c ℓ := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 * c ^ 2 * (c + 1) := by nlinarith
  calc logStarTower c ℓ ≤ 2 ^ logStarTower c ℓ * 1 := by omega
    _ ≤ 2 ^ logStarTower c ℓ * (2 * c ^ 2 * (c + 1)) := Nat.mul_le_mul_left _ h2

private theorem logStarTower_succ_eq (c ℓ : ℕ) :
    logStarTower c (ℓ + 1) = 2 ^ logStarTower c ℓ * (2 * c ^ 2 * (c + 1)) := rfl

/-- Helper: inductive list closure used in Appendix A (`random.tex:1187`) to construct
`R_0 ⊆ R_1 ⊆ ... ⊆ R_c` with injective witnesses of size at most `2 ^ |I|`. -/
private theorem close_bad_list {m n : ℕ} (f : BitString m → BitString n) (I : Finset (Fin m)) :
    ∀ (k : ℕ) (L : List (Fin n)),
      n - L.length ≤ k →
      L.Nodup →
      (∀ (a : ℕ) (ha : a < L.length),
        ∃ (ρ : I → Bool) (x : BitString m),
          (∀ i : I, x i.1 = ρ i) ∧
          (∀ (b : ℕ) (hb : b < a), f x L[b] = false) ∧
          FixedToOne f I ρ L[a]) →
      ∃ L' : List (Fin n),
        L'.Nodup ∧
        (∀ j ∈ L, j ∈ L') ∧
        (∀ (a : ℕ) (ha : a < L'.length),
          ∃ (ρ : I → Bool) (x : BitString m),
            (∀ i : I, x i.1 = ρ i) ∧
            (∀ (b : ℕ) (hb : b < a), f x L'[b] = false) ∧
            FixedToOne f I ρ L'[a]) ∧
        (∀ (ρ : I → Bool) (x : BitString m),
          (∀ i : I, x i.1 = ρ i) →
          (∀ j ∈ L', f x j = false) →
          ∀ i : Fin n, i ∉ L' → ¬FixedToOne f I ρ i) := by
  intro k
  induction k with
  | zero =>
    intro L hk hnd hinv
    have hlen : n ≤ L.length := by omega
    have hfull : ∀ i : Fin n, i ∈ L := fun i => by
      by_contra hnot
      have hcard : L.toFinset.card < n := by
        have hss : L.toFinset ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq =>
            hnot (List.mem_toFinset.1 (heq.symm ▸ Finset.mem_univ i))⟩
        exact (Finset.card_lt_card hss).trans_eq (by simp)
      rw [List.toFinset_card_of_nodup hnd] at hcard
      omega
    exact ⟨L, hnd, fun _ h => h, hinv, fun _ _ _ _ i hi => absurd (hfull i) hi⟩
  | succ k ih =>
    intro L hk hnd hinv
    by_cases hbad : ∃ (ρ : I → Bool) (x : BitString m) (i : Fin n),
        (∀ u : I, x u.1 = ρ u) ∧ (∀ j ∈ L, f x j = false) ∧ i ∉ L ∧ FixedToOne f I ρ i
    · obtain ⟨ρ, x, i, hxρ, hxL, hiL, hfix⟩ := hbad
      let L₁ : List (Fin n) := L ++ [i]
      have hnd₁ : L₁.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton i, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb; subst heq
        exact hiL ha
      have hlen₁ : L₁.length = L.length + 1 := by simp [L₁]
      have hinv₁ : ∀ (a : ℕ) (ha : a < L₁.length),
          ∃ (ρ' : I → Bool) (x' : BitString m),
            (∀ u : I, x' u.1 = ρ' u) ∧
            (∀ (b : ℕ) (hb : b < a), f x' L₁[b] = false) ∧
            FixedToOne f I ρ' L₁[a] := by
        intro a ha
        by_cases hlt : a < L.length
        · obtain ⟨ρ', x', hx', hprev, hfa⟩ := hinv a hlt
          refine ⟨ρ', x', hx', fun b hb => ?_, ?_⟩
          · have hblt : b < L.length := lt_trans hb hlt
            have hget : L₁[b]'(by omega) = L[b]'hblt := List.getElem_append_left hblt
            rw [hget]
            exact hprev b hb
          · have hget : L₁[a]'ha = L[a]'hlt := List.getElem_append_left hlt
            rw [hget]
            exact hfa
        · have haeq : a = L.length := by omega
          refine ⟨ρ, x, hxρ, fun b hb => ?_, ?_⟩
          · have hblt : b < L.length := by omega
            have hget : L₁[b]'(by omega) = L[b]'hblt := List.getElem_append_left hblt
            rw [hget]
            exact hxL L[b] (List.getElem_mem hblt)
          · have hget : L₁[a]'ha = i := by
              simp only [L₁, haeq, List.getElem_append_right (le_refl L.length), Nat.sub_self,
                List.getElem_cons_zero]
            rw [hget]
            exact hfix
      obtain ⟨L', hnd', hsub', hinv', hdone'⟩ := ih L₁ (by omega) hnd₁ hinv₁
      exact ⟨L', hnd', fun j hj => hsub' j (List.mem_append_left [i] hj), hinv', hdone'⟩
    · push Not at hbad
      exact ⟨L, hnd, fun _ h => h, hinv, fun ρ x hxρ hxL i hi => hbad ρ x i hxρ hxL hi⟩

/-- **Appendix A (`sec:majority-log-star`, `random.tex:1175`)**: If `n` is odd, `c ≥ 2`, and
`2 ^ logStarTower c c ≤ (n - 1) / 2`, then no `c`-local function `f : {0, 1}^m → {0, 1}^n` has
image `Maj_n⁻¹(1)` (yielding the `Ω(log* n)` locality lower bound). -/
theorem majority_locality_tower_bound {m n c : ℕ} (hodd : Odd n) (hc2 : 2 ≤ c)
    (hn : 2 ^ logStarTower c c ≤ (n - 1) / 2)
    {f : BitString m → BitString n} (hloc : IsLocal c f) :
    Set.range f ≠ {x : BitString n | majority n x = true} := by
  classical
  intro himg
  have hc1 : 1 ≤ c := by omega
  have hB0_le : 1 ≤ logStarTower c c := logStarTower_pos c hc1 c
  have h2Bc_ge2 : 2 ≤ 2 ^ logStarTower c c := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ logStarTower c c := Nat.pow_le_pow_right (by omega) hB0_le
  have hn5 : 5 ≤ n := by omega
  let I (ℓ : ℕ) : Finset (Fin m) :=
    Finset.univ.filter fun u => c * n < logStarTower c ℓ * (affectedOutputs f u).card
  have hI_mono : ∀ ℓ₁ ℓ₂, ℓ₁ ≤ ℓ₂ → I ℓ₁ ⊆ I ℓ₂ := by
    intro ℓ₁ ℓ₂ hle u hu
    have hlt := (Finset.mem_filter.1 hu).2
    have hBm := logStarTower_mono c hc1 hle
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ hBm)⟩
  have hI_card : ∀ ℓ, (I ℓ).card ≤ logStarTower c ℓ := by
    intro ℓ
    have hsum : (I ℓ).card * (c * n) ≤ logStarTower c ℓ * (c * n) := by
      calc (I ℓ).card * (c * n)
          = ∑ _u ∈ I ℓ, (c * n) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ I ℓ, logStarTower c ℓ * (affectedOutputs f u).card :=
            Finset.sum_le_sum fun u hu => le_of_lt (Finset.mem_filter.1 hu).2
        _ = logStarTower c ℓ * ∑ u ∈ I ℓ, (affectedOutputs f u).card := by rw [Finset.mul_sum]
        _ ≤ logStarTower c ℓ * ∑ u : Fin m, (affectedOutputs f u).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
        _ ≤ logStarTower c ℓ * (n * c) :=
            Nat.mul_le_mul_left _ (sum_card_affectedOutputs_le_of_isLocal hloc)
        _ = logStarTower c ℓ * (c * n) := by ring
    exact Nat.le_of_mul_le_mul_right hsum (by positivity)
  have hchain : ∃ R : ℕ → List (Fin n),
      (∀ ℓ, (R ℓ).Nodup) ∧
      (∀ ℓ, (R ℓ).length ≤ 2 ^ logStarTower c ℓ) ∧
      (∀ ℓ j, j ∈ R ℓ → j ∈ R (ℓ + 1)) ∧
      (∀ ℓ (ρ : I ℓ → Bool) (x : BitString m),
        (∀ u : I ℓ, x u.1 = ρ u) →
        (∀ j ∈ R ℓ, f x j = false) →
        ∀ i : Fin n, i ∉ R ℓ → ¬FixedToOne f (I ℓ) ρ i) := by
    let P (ℓ : ℕ) (L : List (Fin n)) : Prop :=
      L.Nodup ∧
      (∀ (a : ℕ) (ha : a < L.length),
        ∃ (ρ : I ℓ → Bool) (x : BitString m),
          (∀ u : I ℓ, x u.1 = ρ u) ∧
          (∀ (b : ℕ) (hb : b < a), f x L[b] = false) ∧
          FixedToOne f (I ℓ) ρ L[a]) ∧
      (∀ (ρ : I ℓ → Bool) (x : BitString m),
        (∀ u : I ℓ, x u.1 = ρ u) →
        (∀ j ∈ L, f x j = false) →
        ∀ i : Fin n, i ∉ L → ¬FixedToOne f (I ℓ) ρ i)
    have hbase : ∃ L, P 0 L := by
      obtain ⟨L', hnd', _, hinv', hdone'⟩ := close_bad_list f (I 0) n [] (by simp) List.nodup_nil
        (fun a ha => by simp at ha)
      exact ⟨L', hnd', hinv', hdone'⟩
    have hstep : ∀ ℓ L, P ℓ L → ∃ L', P (ℓ + 1) L' ∧ ∀ j ∈ L, j ∈ L' := by
      intro ℓ L ⟨hnd, hinv, _⟩
      have hinv_lift : ∀ (a : ℕ) (ha : a < L.length),
          ∃ (ρ' : I (ℓ + 1) → Bool) (x : BitString m),
            (∀ u : I (ℓ + 1), x u.1 = ρ' u) ∧
            (∀ (b : ℕ) (hb : b < a), f x L[b] = false) ∧
            FixedToOne f (I (ℓ + 1)) ρ' L[a] := by
        intro a ha
        obtain ⟨ρ, x, hxρ, hprev, hfix⟩ := hinv a ha
        refine ⟨fun u => x u.1, x, fun _ => rfl, hprev, fixedToOne_iff.2 fun y hy => ?_⟩
        refine (fixedToOne_iff.1 hfix) y fun u => ?_
        have hu' : u.1 ∈ I (ℓ + 1) := hI_mono ℓ (ℓ + 1) (Nat.le_succ ℓ) u.2
        exact (hy ⟨u.1, hu'⟩).trans (hxρ u)
      obtain ⟨L', hnd', hsub', hinv', hdone'⟩ :=
        close_bad_list f (I (ℓ + 1)) n L (by omega) hnd hinv_lift
      exact ⟨L', ⟨hnd', hinv', hdone'⟩, hsub'⟩
    let build : (ℓ : ℕ) → {L : List (Fin n) // P ℓ L} :=
      Nat.rec ⟨hbase.choose, hbase.choose_spec⟩ fun ℓ prev =>
        ⟨(hstep ℓ prev.1 prev.2).choose, (hstep ℓ prev.1 prev.2).choose_spec.1⟩
    have hlen_of_P : ∀ ℓ L, P ℓ L → L.length ≤ 2 ^ logStarTower c ℓ := by
      intro ℓ L ⟨_, hinv, _⟩
      let ρfun : Fin L.length → (I ℓ → Bool) := fun a => (hinv a.val a.isLt).choose
      have hinj : Function.Injective ρfun := by
        intro a b heq
        by_contra hne
        rcases Nat.lt_or_gt.1 (Fin.val_ne_of_ne hne) with hab | hba
        · obtain ⟨x_b, hx_b, hprev_b, _⟩ := (hinv b.val b.isLt).choose_spec
          obtain ⟨_, _, _, hfix_a⟩ := (hinv a.val a.isLt).choose_spec
          exact Bool.false_ne_true ((hprev_b a.val hab).symm.trans
            ((fixedToOne_iff.1 hfix_a) x_b fun u => (hx_b u).trans (congrFun heq.symm u)))
        · obtain ⟨x_a, hx_a, hprev_a, _⟩ := (hinv a.val a.isLt).choose_spec
          obtain ⟨_, _, _, hfix_b⟩ := (hinv b.val b.isLt).choose_spec
          exact Bool.false_ne_true ((hprev_a b.val hba).symm.trans
            ((fixedToOne_iff.1 hfix_b) x_a fun u => (hx_a u).trans (congrFun heq u)))
      calc L.length = Fintype.card (Fin L.length) := by simp
        _ ≤ Fintype.card (I ℓ → Bool) := Fintype.card_le_of_injective ρfun hinj
        _ = 2 ^ (I ℓ).card := by simp [Fintype.card_bool]
        _ ≤ 2 ^ logStarTower c ℓ := Nat.pow_le_pow_right (by omega) (hI_card ℓ)
    refine ⟨fun ℓ => (build ℓ).1, fun ℓ => (build ℓ).2.1,
      fun ℓ => hlen_of_P ℓ (build ℓ).1 (build ℓ).2,
      fun ℓ j hj => (hstep ℓ (build ℓ).1 (build ℓ).2).choose_spec.2 j hj,
      fun ℓ => (build ℓ).2.2.2⟩
  obtain ⟨Rlist, hRnd, hRlen, hRstep, hRdone⟩ := hchain
  let R (ℓ : ℕ) : Finset (Fin n) := (Rlist ℓ).toFinset
  have hR_card : ∀ ℓ, (R ℓ).card ≤ 2 ^ logStarTower c ℓ := fun ℓ => by
    rw [List.toFinset_card_of_nodup (hRnd ℓ)]; exact hRlen ℓ
  have hR_mono : ∀ ℓ₁ ℓ₂, ℓ₁ ≤ ℓ₂ → R ℓ₁ ⊆ R ℓ₂ := by
    intro ℓ₁ ℓ₂ hle
    induction hle with
    | refl => exact Finset.Subset.refl _
    | step _ ih =>
      intro j hj
      exact List.mem_toFinset.2 (hRstep _ j (List.mem_toFinset.1 (ih hj)))
  let BadAt (ℓ : ℕ) : Finset (Fin n) :=
    (R ℓ).biUnion fun j =>
      ((affectingInputs f j) \ I (ℓ + 1)).biUnion (affectedOutputs f)
  let Bad : Finset (Fin n) := R c ∪ (Finset.range (c + 1)).biUnion BadAt
  have hBadAt_card : ∀ ℓ, (BadAt ℓ).card * (2 * (c + 1)) ≤ n := by
    intro ℓ
    have hmul : (BadAt ℓ).card * logStarTower c (ℓ + 1) ≤
        2 ^ logStarTower c ℓ * c ^ 2 * n := by
      have h1 : (BadAt ℓ).card ≤ ∑ j ∈ R ℓ, ∑ u ∈ affectingInputs f j \ I (ℓ + 1),
          (affectedOutputs f u).card := by
        calc (BadAt ℓ).card
            ≤ ∑ j ∈ R ℓ, (((affectingInputs f j) \ I (ℓ + 1)).biUnion
                (affectedOutputs f)).card := Finset.card_biUnion_le
          _ ≤ ∑ j ∈ R ℓ, ∑ u ∈ affectingInputs f j \ I (ℓ + 1),
                (affectedOutputs f u).card :=
              Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
      calc (BadAt ℓ).card * logStarTower c (ℓ + 1)
          ≤ (∑ j ∈ R ℓ, ∑ u ∈ affectingInputs f j \ I (ℓ + 1),
              (affectedOutputs f u).card) * logStarTower c (ℓ + 1) :=
            Nat.mul_le_mul_right _ h1
        _ = ∑ j ∈ R ℓ, ∑ u ∈ affectingInputs f j \ I (ℓ + 1),
              logStarTower c (ℓ + 1) * (affectedOutputs f u).card := by
            simp_rw [Finset.sum_mul, mul_comm _ (logStarTower c (ℓ + 1))]
        _ ≤ ∑ j ∈ R ℓ, ∑ _u ∈ affectingInputs f j \ I (ℓ + 1), (c * n) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u hu => ?_
            have hnotI : u ∉ I (ℓ + 1) := (Finset.mem_sdiff.1 hu).2
            have hle : logStarTower c (ℓ + 1) * (affectedOutputs f u).card ≤ c * n := by
              simpa [I] using hnotI
            exact hle
        _ ≤ ∑ _j ∈ R ℓ, (c * (c * n)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _
              ((Finset.card_le_card Finset.sdiff_subset).trans (isLocal_iff.1 hloc j))
        _ = (R ℓ).card * (c * (c * n)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ logStarTower c ℓ * (c * (c * n)) := Nat.mul_le_mul_right _ (hR_card ℓ)
        _ = 2 ^ logStarTower c ℓ * c ^ 2 * n := by ring
    rw [logStarTower_succ_eq] at hmul
    have hpos : 0 < 2 ^ logStarTower c ℓ * c ^ 2 := by positivity
    have hmul' : ((BadAt ℓ).card * (2 * (c + 1))) * (2 ^ logStarTower c ℓ * c ^ 2) ≤
        n * (2 ^ logStarTower c ℓ * c ^ 2) := by
      calc ((BadAt ℓ).card * (2 * (c + 1))) * (2 ^ logStarTower c ℓ * c ^ 2)
          = (BadAt ℓ).card * (2 ^ logStarTower c ℓ * (2 * c ^ 2 * (c + 1))) := by ring
        _ ≤ 2 ^ logStarTower c ℓ * c ^ 2 * n := hmul
        _ = n * (2 ^ logStarTower c ℓ * c ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_right hmul' hpos
  have hBad_lt : Bad.card < n := by
    have hsum_bad : ((Finset.range (c + 1)).biUnion BadAt).card * 2 ≤ n := by
      have h1 : ((Finset.range (c + 1)).biUnion BadAt).card * (2 * (c + 1)) ≤
          (c + 1) * n := by
        calc ((Finset.range (c + 1)).biUnion BadAt).card * (2 * (c + 1))
            ≤ (∑ ℓ ∈ Finset.range (c + 1), (BadAt ℓ).card) * (2 * (c + 1)) :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ ℓ ∈ Finset.range (c + 1), (BadAt ℓ).card * (2 * (c + 1)) := Finset.sum_mul ..
          _ ≤ ∑ _ℓ ∈ Finset.range (c + 1), n := Finset.sum_le_sum fun ℓ _ => hBadAt_card ℓ
          _ = (c + 1) * n := by simp
      have h1' : (((Finset.range (c + 1)).biUnion BadAt).card * 2) * (c + 1) ≤ n * (c + 1) := by
        linarith
      exact Nat.le_of_mul_le_mul_right h1' (by omega)
    have hB : Bad.card ≤ (R c).card + ((Finset.range (c + 1)).biUnion BadAt).card :=
      Finset.card_union_le _ _
    have hRc := hR_card c
    obtain ⟨r, hr⟩ := hodd
    omega
  have hGood_ne : (Finset.univ \ Bad : Finset (Fin n)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have hle : n ≤ Bad.card := by
      simpa using Finset.card_le_card hsub
    omega
  obtain ⟨i, hi_mem⟩ := hGood_ne
  have hi_notBad : i ∉ Bad := (Finset.mem_sdiff.1 hi_mem).2
  have hi_notRc : i ∉ R c := fun h => hi_notBad (Finset.mem_union_left _ h)
  have hex_input : ∀ ℓ : Fin (c + 1),
      ∃ u ∈ affectingInputs f i, u ∈ I (ℓ.val + 1) ∧ u ∉ I ℓ.val := by
    intro ℓ
    by_contra hno
    push Not at hno
    have hi_notRl : i ∉ R ℓ.val := fun h => hi_notRc (hR_mono ℓ.val c (by omega) h)
    let N : Finset (Fin n) :=
      insert i ((affectingInputs f i \ I ℓ.val).biUnion (affectedOutputs f))
    have hnotI1 : ∀ u ∈ affectingInputs f i \ I ℓ.val, u ∉ I (ℓ.val + 1) := fun u hu hu1 =>
      (Finset.mem_sdiff.1 hu).2 (hno u (Finset.mem_sdiff.1 hu).1 hu1)
    have hdisj : Disjoint N (R ℓ.val) := by
      rw [Finset.disjoint_left]
      intro j hjN hjR
      rcases Finset.mem_insert.1 hjN with rfl | hjU
      · exact hi_notRl hjR
      · obtain ⟨u, hu, huj⟩ := Finset.mem_biUnion.1 hjU
        have hu_aff_j : u ∈ affectingInputs f j :=
          (mem_affectingInputs f u j).2 ((mem_affectedOutputs f u j).1 huj)
        have hu_aff_i : i ∈ affectedOutputs f u :=
          (mem_affectedOutputs f u i).2 ((mem_affectingInputs f u i).1 (Finset.mem_sdiff.1 hu).1)
        have hi_bad : i ∈ BadAt ℓ.val :=
          Finset.mem_biUnion.2 ⟨j, hjR, Finset.mem_biUnion.2
            ⟨u, Finset.mem_sdiff.2 ⟨hu_aff_j, hnotI1 u hu⟩, hu_aff_i⟩⟩
        exact hi_notBad (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨ℓ.val, Finset.mem_range.2 ℓ.isLt, hi_bad⟩))
    have hN_card : N.card ≤ (n + 1) / 2 := by
      have hB1 : 4 * c ^ 2 * (c + 1) ≤ logStarTower c (ℓ.val + 1) := by
        calc 4 * c ^ 2 * (c + 1) = logStarTower c 1 := by simp [logStarTower]; ring
          _ ≤ logStarTower c (ℓ.val + 1) := logStarTower_mono c hc1 (by omega)
      have hU_mul : ((affectingInputs f i \ I ℓ.val).biUnion (affectedOutputs f)).card *
          logStarTower c (ℓ.val + 1) ≤ c ^ 2 * n := by
        calc _ ≤ (∑ u ∈ affectingInputs f i \ I ℓ.val, (affectedOutputs f u).card) *
                logStarTower c (ℓ.val + 1) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ u ∈ affectingInputs f i \ I ℓ.val,
                logStarTower c (ℓ.val + 1) * (affectedOutputs f u).card := by
              simp_rw [Finset.sum_mul, mul_comm _ (logStarTower c (ℓ.val + 1))]
          _ ≤ ∑ _u ∈ affectingInputs f i \ I ℓ.val, (c * n) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hnot := hnotI1 u hu
              simpa [I] using hnot
          _ ≤ c * (c * n) := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _
                ((Finset.card_le_card Finset.sdiff_subset).trans (isLocal_iff.1 hloc i))
          _ = c ^ 2 * n := by ring
      have hU_le : ((affectingInputs f i \ I ℓ.val).biUnion (affectedOutputs f)).card * 12 ≤ n := by
        have h1 : 12 * c ^ 2 ≤ logStarTower c (ℓ.val + 1) := by nlinarith
        have h2 : ((affectingInputs f i \ I ℓ.val).biUnion (affectedOutputs f)).card *
            (12 * c ^ 2) ≤ n * c ^ 2 := by
          calc _ ≤ ((affectingInputs f i \ I ℓ.val).biUnion (affectedOutputs f)).card *
                  logStarTower c (ℓ.val + 1) := Nat.mul_le_mul_left _ h1
            _ ≤ c ^ 2 * n := hU_mul
            _ = n * c ^ 2 := by ring
        have h3 : (((affectingInputs f i \ I ℓ.val).biUnion (affectedOutputs f)).card * 12) *
            c ^ 2 ≤ n * c ^ 2 := by linarith
        exact Nat.le_of_mul_le_mul_right h3 (by positivity)
      have hN1 : N.card ≤ ((affectingInputs f i \ I ℓ.val).biUnion (affectedOutputs f)).card + 1 :=
        Finset.card_insert_le _ _
      omega
    have hRl_le : (R ℓ.val).card ≤ (n - 1) / 2 :=
      (Finset.card_le_card (hR_mono ℓ.val c (by omega))).trans ((hR_card c).trans hn)
    have hneed : (n + 1) / 2 - N.card ≤ ((R ℓ.val ∪ N)ᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj.symm]
      obtain ⟨r, hr⟩ := hodd
      omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hneed
    have hEdisj : Disjoint (R ℓ.val ∪ N) E := Finset.subset_compl_iff_disjoint_left.1 hEsub
    have hNEdisj : Disjoint N E := hEdisj.mono_left Finset.subset_union_right
    have hREdisj : Disjoint (R ℓ.val) E := hEdisj.mono_left Finset.subset_union_left
    let v : BitString n := fun j => decide (j ∈ N ∪ E)
    have hv_wt : weight v = (n + 1) / 2 := by
      rw [weight]
      have hf : (Finset.univ.filter fun j : Fin n => v j = true) = N ∪ E := by ext j; simp [v]
      rw [hf, Finset.card_union_of_disjoint hNEdisj, hEcard]
      omega
    have hv_mem : v ∈ Set.range f := by
      rw [himg, Set.mem_ofPred_eq, majority_eq_true_iff, hv_wt]
    obtain ⟨α, hα⟩ := hv_mem
    have hα_R : ∀ j ∈ Rlist ℓ.val, f α j = false := by
      intro j hj
      have hjR : j ∈ R ℓ.val := List.mem_toFinset.2 hj
      rw [hα]
      have hnotNE : j ∉ N ∪ E := by
        intro h
        rcases Finset.mem_union.1 h with hjN | hjE
        · exact Finset.disjoint_left.1 hdisj hjN hjR
        · exact Finset.disjoint_left.1 hREdisj hjR hjE
      simp only [v, decide_eq_false_iff_not]
      exact hnotNE
    have hnotFix : ¬FixedToOne f (I ℓ.val) (fun u => α u.1) i :=
      hRdone ℓ.val (fun u => α u.1) α (fun _ => rfl) hα_R i
        (fun h => hi_notRl (List.mem_toFinset.2 h))
    rw [fixedToOne_iff] at hnotFix
    push Not at hnotFix
    obtain ⟨β, hβα, hβi_ne⟩ := hnotFix
    have hβi : f β i = false := Bool.eq_false_iff.2 hβi_ne
    let γ : BitString m := fun u => if u ∈ affectingInputs f i \ I ℓ.val then β u else α u
    have hγi : f γ i = false := by
      rw [← hβi]
      refine eval_eq_of_eq_on_affectingInputs f i fun u hu => ?_
      by_cases huI : u ∈ I ℓ.val
      · have hnot : u ∉ affectingInputs f i \ I ℓ.val := fun h => (Finset.mem_sdiff.1 h).2 huI
        simp only [γ, hnot, ↓reduceIte]
        exact (hβα ⟨u, huI⟩).symm
      · have hmem : u ∈ affectingInputs f i \ I ℓ.val := Finset.mem_sdiff.2 ⟨hu, huI⟩
        simp only [γ, hmem, ↓reduceIte]
    have hγ_le : ∀ j : Fin n, f γ j ≤ f α j := by
      intro j
      by_cases hjN : j ∈ N
      · rw [hα]; simp only [v, Finset.mem_union, hjN, true_or, decide_true, Bool.le_true]
      · have heq : f γ j = f α j := by
          refine eval_eq_of_eq_on_affectingInputs f j fun u hu => ?_
          have hnot : u ∉ affectingInputs f i \ I ℓ.val := fun hu' =>
            hjN (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
              ⟨u, hu', (mem_affectedOutputs f u j).2 ((mem_affectingInputs f u j).1 hu)⟩))
          simp only [γ, hnot, ↓reduceIte]
        rw [heq]
    have hlt : weight (f γ) < weight (f α) := by
      rw [weight, weight]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun heq => ?_⟩)
      · have hj1 : f γ j = true := (Finset.mem_filter.1 hj).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          le_antisymm (Bool.le_true _) (hj1 ▸ hγ_le j)⟩
      · have hi_in : i ∈ Finset.univ.filter fun j : Fin n => f α j = true :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hα]; simp [v, N]⟩
        rw [← heq, Finset.mem_filter] at hi_in
        exact Bool.false_ne_true (hγi.symm.trans hi_in.2)
    have hmaj : (n + 1) / 2 ≤ weight (f γ) := by
      have hmem : f γ ∈ {z : BitString n | majority n z = true} := himg ▸ ⟨γ, rfl⟩
      exact majority_eq_true_iff.1 hmem
    rw [hα, hv_wt] at hlt
    omega
  choose u hu_aff hu_in hu_out using hex_input
  have hinj : Function.Injective u := by
    intro ℓ₁ ℓ₂ heq
    by_contra hne
    rcases Nat.lt_or_gt.1 (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hu_out ℓ₂ (heq ▸ hI_mono (ℓ₁.val + 1) ℓ₂.val (by omega) (hu_in ℓ₁))
    · exact hu_out ℓ₁ (heq.symm ▸ hI_mono (ℓ₂.val + 1) ℓ₁.val (by omega) (hu_in ℓ₂))
  have hcard_ge : c + 1 ≤ (affectingInputs f i).card := by
    calc c + 1 = (Finset.univ : Finset (Fin (c + 1))).card := by simp
      _ = (Finset.univ.image u).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (affectingInputs f i).card := Finset.card_le_card fun x hx => by
          obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.1 hx
          exact hu_aff ℓ
  have hcard_le : (affectingInputs f i).card ≤ c := isLocal_iff.1 hloc i
  omega

end Papers.arxiv_2305_04363
