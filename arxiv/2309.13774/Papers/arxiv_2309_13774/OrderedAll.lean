module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v4),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.GuardedCoS2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonsymmetrised CoS-2 with Full Vertex Ordering and `n = 2` Orbit Erratum

Formalizes the fully nonsymmetrised CoS-2 layered DAG (`cos2OrderedAllGraph`) from Section II.E
(`main.tex:128-137`, `Fig_FLOP_orderedV.pdf`), proving exact diagram evaluation, `O(n 2^n)` node /
`O(n^2 2^n)` edge bounds, the `Hyperoctahedral (n - 1)` orbit bijection on `stabZeroHom n`, and
the `n = 2` counterexample showing `10` representatives for `5` `B_2`-orbits (`main.tex:128`).

## Source correspondence & errata
- `main.tex` (Section II.E, lines 128-137) and
  `Fig_FLOP_orderedV.pdf`.
- Erratum (`main.tex:128`): pinning vertex `0` reduces symmetry only to `stabZeroHom n ≃ B_{n-1}`
  (`orderedAll_orbit_equiv`), leaving `2` representatives per `B_2`-orbit at `n = 2`
  (`orderedAll_n2_card_eq_ten`, `orderedAll_n2_same_orbit_counterexample`).
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Part 1: Guarded CoS-2 DAG for Full Vertex Ordering -/

/-- Full-vertex-ordering guard (`main.tex:128`): requires lower vertex `v < n` to have `v = 0` or
`v - 1 ∈ V`, and upper vertex `v ≥ n` to have `v - n ∈ V`. -/
def orderedAllGuard (n : ℕ) (V : Finset (Fin (2 * n))) (v : Fin (2 * n)) : Prop :=
  if _hv : v.val < n then v.val = 0 ∨ ⟨v.val - 1, by omega⟩ ∈ V else ⟨v.val - n, by omega⟩ ∈ V

instance instDecidableOrderedAllGuard (n : ℕ) (V : Finset (Fin (2 * n))) (v : Fin (2 * n)) :
    Decidable (orderedAllGuard n V v) :=
  if hv : v.val < n then
    decidable_of_iff (v.val = 0 ∨ ⟨v.val - 1, by omega⟩ ∈ V) (by simp [orderedAllGuard, hv])
  else decidable_of_iff (⟨v.val - n, by omega⟩ ∈ V) (by simp [orderedAllGuard, hv])

theorem orderedAllGuard_iff (n : ℕ) (V : Finset (Fin (2 * n))) (v : Fin (2 * n)) :
    orderedAllGuard n V v ↔
      (v.val < n → v.val = 0 ∨ ⟨v.val - 1, by omega⟩ ∈ V) ∧
      (n ≤ v.val → ⟨v.val - n, by omega⟩ ∈ V) := by
  dsimp only [orderedAllGuard]; split_ifs with hv
  · exact ⟨fun h ↦ ⟨fun _ ↦ h, fun hn ↦ by omega⟩, fun ⟨h, _⟩ ↦ h hv⟩
  · exact ⟨fun h ↦ ⟨fun hlt ↦ (hv hlt).elim, fun _ ↦ h⟩, fun ⟨_, h⟩ ↦ h (by omega)⟩

/-- Guarded CoS-2 layered DAG with full vertex ordering (`main.tex:128`, `Fig_FLOP_orderedV.pdf`).
-/
def cos2OrderedAllGraph (n N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : LayeredDAG (2 * n) (CoS2Node n) R :=
  guardedCoS2Graph n (canonicalPairing n) (orderedAllGuard n) N g

theorem cos2OrderedAllGraph_def (n N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    cos2OrderedAllGraph n N g =
      guardedCoS2Graph n (canonicalPairing n) (orderedAllGuard n) N g := by rfl

/-- Exact evaluation of `cos2OrderedAllGraph`: equals the signed, `N^m`-weighted sum over all
connected permutations satisfying `OrderedAllP n`. -/
theorem cos2OrderedAllGraph_eval_eq_sum (n : ℕ)
    [DecidablePred (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedAllP n σ)]
    (N : ℕ) {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (cos2OrderedAllGraph n N g).totalVal =
      ∑ σ ∈ Finset.univ.filter (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedAllP n σ),
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ := by
  rw [cos2OrderedAllGraph_def]
  refine guardedCoS2Graph_eval_eq_sum n (orderedAllGuard n)
    (fun l ↦ PrefixOrderedEnds n l ∧ PrefixOrderedVerts n l) ?_ ?_ (fun l v' _ ↦ ?_) _
    (fun σ ↦ by rw [orderedAllP_iff]) N g
  · rw [prefixOrderedEnds_iff, prefixOrderedVerts_iff]
    exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  · intro hn v₀ hv₀; rw [prefixOrderedEnds_iff, prefixOrderedVerts_iff]
    refine ⟨fun j hj hge ↦ ?_, fun j hj _ ↦ ?_⟩ <;>
      (simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj)
    · simp only [List.getElem_cons_zero, hv₀] at hge; omega
    · left; simp [hv₀]
  · rw [prefixOrderedEnds_append_singleton, prefixOrderedVerts_append_singleton,
      orderedAllGuard_iff]
    refine ⟨fun ⟨⟨he, hve⟩, hv, hvv⟩ ↦ ⟨⟨he, hv⟩, hvv, fun hn ↦ hve.elim (by omega) id⟩,
      fun ⟨⟨he, hv⟩, h1, h2⟩ ↦ ⟨⟨he, ?_⟩, hv, h1⟩⟩
    exact (Nat.lt_or_ge v'.val n).elim Or.inl (fun hge ↦ Or.inr (h2 hge))

/-! ### Part 2: Reachability Invariant and `O(n 2^n)` Node / `O(n^2 2^n)` Edge Bounds -/

private lemma orderedAll_inv_insert_upper {n k : ℕ} {V : Finset (Fin (2 * n))} {v : Fin (2 * n)}
    (hlow : ∀ i : Fin n, ⟨i.val, by omega⟩ ∈ V ↔ i.val < k)
    (hup : ∀ i : Fin n, ⟨i.val + n, by omega⟩ ∈ V → i.val < k)
    (hge : ¬ v.val < n) (hk : v.val - n < k) :
    (∀ i : Fin n, ⟨i.val, by omega⟩ ∈ insert v V ↔ i.val < k) ∧
    (∀ i : Fin n, ⟨i.val + n, by omega⟩ ∈ insert v V → i.val < k) :=
  ⟨fun i ↦ by rw [Finset.mem_insert, hlow i]; exact ⟨fun h ↦ h.elim (fun e ↦ by
      have := congrArg Fin.val e; dsimp at this; omega) id, Or.inr⟩,
   fun i hi ↦ (Finset.mem_insert.mp hi).elim
    (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) (hup i)⟩

/-- Exact reachability invariant for `orderedAllGuard`: visited lower vertices form a prefix
`{0, ..., k - 1}`, visited upper vertices lie in `{n, ..., n + k - 1}`, and if `head ≠ 0` then
`head = i + n` with all `j + n` for `j ≤ i` already visited. -/
theorem isGuardedCoS2Reachable_orderedAll_inv {n : ℕ} :
    ∀ {l : ℕ} {s : CoS2State n},
      IsGuardedCoS2Reachable (canonicalPairing n) (orderedAllGuard n) l s →
      l < 2 * n ∧ s.visited.card = l + 1 ∧ s.head ∈ s.visited ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
          (∀ i : Fin n, ⟨i.val, by omega⟩ ∈ s.visited ↔ i.val < k) ∧
          (∀ i : Fin n, ⟨i.val + n, by omega⟩ ∈ s.visited → i.val < k) ∧
          (s.head = ⟨0, Fin.pos s.head⟩ ∨ ∃ i : Fin n, i.val < k ∧
            s.head = ⟨i.val + n, by omega⟩ ∧
            ∀ j : Fin n, j.val ≤ i.val → ⟨j.val + n, by omega⟩ ∈ s.visited)
  | 0, s, hreach => by
    obtain ⟨hn, rfl⟩ := (isGuardedCoS2Reachable_zero _ _ _).mp hreach
    refine ⟨by omega, by simp, by simp, 1, le_rfl, hn,
      fun i ↦ by simp only [Finset.mem_singleton, Fin.ext_iff]; omega,
      fun i hi ↦ by simp only [Finset.mem_singleton, Fin.ext_iff] at hi; omega, Or.inl rfl⟩
  | l + 1, s', hreach => by
    obtain ⟨hlt, s, hs, b, v, hstep⟩ := (isGuardedCoS2Reachable_succ _ _ _ _).mp hreach
    obtain ⟨_, hcard, hhead, k, hk1, hkn, hlow, hup, hhead_inv⟩ :=
      isGuardedCoS2Reachable_orderedAll_inv hs
    obtain ⟨hgd, hcos⟩ := (guardedCoS2Step_eq_some_iff _ _ _ _ _ _).mp hstep
    rw [orderedAllGuard_iff] at hgd
    have h0_mem : ⟨0, by omega⟩ ∈ s.visited := (hlow ⟨0, by omega⟩).mpr hk1
    cases b
    · obtain ⟨hv_not, _, rfl⟩ := (cos2Step_false_eq_some_iff _ _ _ _).mp hcos
      refine ⟨hlt, by rw [Finset.card_insert_of_notMem hv_not, hcard],
        Finset.mem_insert_of_mem hhead, ?_⟩
      have hhead_pres (k' : ℕ) (hk' : k ≤ k') : s.head = ⟨0, Fin.pos s.head⟩ ∨
          ∃ i : Fin n, i.val < k' ∧ s.head = ⟨i.val + n, by omega⟩ ∧
            ∀ j : Fin n, j.val ≤ i.val → ⟨j.val + n, by omega⟩ ∈ insert v s.visited :=
        hhead_inv.elim Or.inl fun ⟨i, hik, heq, hall⟩ ↦
          Or.inr ⟨i, hik.trans_le hk', heq, fun j hj ↦ Finset.mem_insert_of_mem (hall j hj)⟩
      by_cases hv_lt : v.val < n
      · have hv_ne0 : v.val ≠ 0 :=
          fun h0 ↦ hv_not ((show v = ⟨0, by omega⟩ from Fin.ext h0) ▸ h0_mem)
        have hpred_lt := (hlow ⟨v.val - 1, by omega⟩).mp ((hgd.1 hv_lt).resolve_left hv_ne0)
        have hge_k : k ≤ v.val := by
          by_contra hlt_k; exact hv_not ((hlow ⟨v.val, hv_lt⟩).mpr (by dsimp; omega))
        have hvk : v.val = k := by dsimp only at hpred_lt; omega
        refine ⟨k + 1, by omega, by omega, fun i ↦ ?_, fun i hi ↦ ?_, hhead_pres _ (by omega)⟩
        · rw [Finset.mem_insert, hlow i, Fin.ext_iff]; dsimp only; omega
        · rw [Finset.mem_insert, Fin.ext_iff] at hi
          exact hi.elim (fun heq ↦ by dsimp only at heq; omega)
            (fun hi ↦ Nat.lt_succ_of_lt (hup i hi))
      · have hlow_lt := (hlow ⟨v.val - n, by omega⟩).mp (hgd.2 (by omega))
        obtain ⟨hl', hu'⟩ := orderedAll_inv_insert_upper hlow hup hv_lt hlow_lt
        exact ⟨k, hk1, hkn, hl', hu', hhead_pres k le_rfl⟩
    · obtain ⟨hv_not, hnext, rfl⟩ := (cos2Step_true_eq_some_iff _ _ _ _).mp hcos
      obtain ⟨_, hbv_mem, hmin⟩ := (cos2NextHead?_eq_some_iff _ _ _).mp hnext
      set u := (canonicalPairing n).bar v
      have hbar_u : (canonicalPairing n).bar u = v := by simp [u]
      have hu_lt : u.val < n := by
        by_contra hu_ge; push Not at hu_ge
        let i : Fin n := ⟨u.val - n, by have := u.isLt; omega⟩
        have hi_lt : i.val < k := hup i ((Fin.ext (by dsimp [i]; omega) :
          (⟨i.val + n, by omega⟩ : Fin (2 * n)) = u) ▸ hbv_mem)
        have hbu_eq : (canonicalPairing n).bar u = ⟨i.val, by omega⟩ :=
          Fin.ext (by dsimp [i]; simpa using canonicalPairing_bar_ge u hu_ge)
        exact hv_not (hbar_u ▸ hbu_eq ▸ (hlow i).mpr hi_lt)
      let i : Fin n := ⟨u.val, hu_lt⟩
      have hi_lt : i.val < k := (hlow i).mp hbv_mem
      have hi_lt' : u.val < k := hi_lt
      have hv_eq : v = ⟨i.val + n, by omega⟩ :=
        hbar_u.symm.trans (Fin.ext (canonicalPairing_bar_lt u hu_lt))
      obtain ⟨hl', hu'⟩ := orderedAll_inv_insert_upper hlow hup (v := v)
        (by rw [hv_eq]; dsimp [i]; omega) (by rw [hv_eq]; dsimp [i]; omega)
      refine ⟨hlt, by rw [Finset.card_insert_of_notMem hv_not, hcard],
        Finset.mem_insert_self _ _, k, hk1, hkn, hl', hu',
        Or.inr ⟨i, hi_lt, hv_eq, fun j hj ↦ ?_⟩⟩
      rw [Finset.mem_insert]; by_cases hji : j.val = i.val
      · exact Or.inl (Fin.ext (by simp [hv_eq, hji]))
      · by_contra hnot; push Not at hnot
        have hbar_j : (canonicalPairing n).bar ⟨j.val, by omega⟩ = ⟨j.val + n, by omega⟩ :=
          Fin.ext (canonicalPairing_bar_lt _ j.isLt)
        have hle := hmin ⟨j.val, by omega⟩ ((hlow j).mpr (by omega)) (hbar_j ▸ hnot.2)
        change u.val ≤ j.val at hle; have hui : i.val = u.val := rfl; omega

private lemma sum_pow_two_fin : ∀ m : ℕ, (∑ j : Fin m, 2 ^ j.val) + 1 = 2 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    have := sum_pow_two_fin m; omega

private lemma orderedAll_out_of_range {n k : ℕ} {V : Finset (Fin (2 * n))}
    (hup : ∀ i : Fin n, ⟨i.val + n, by omega⟩ ∈ V → i.val < k)
    {x : Fin (2 * n)} (hx : ¬ x.val < n) (hk : ¬ x.val - n < k) : x ∉ V := fun hxV ↦
  hk (hup ⟨x.val - n, by have := x.isLt; omega⟩ ((Fin.ext (by dsimp; omega) :
    (⟨(⟨x.val - n, by have := x.isLt; omega⟩ : Fin n).val + n, by
      have := x.isLt; omega⟩ : Fin (2 * n)) = x) ▸ hxV))

private theorem orderedAll_reachable_set_exists (n : ℕ) :
    ∃ S : Finset (Finset (Fin (2 * n)) × Fin (2 * n)),
      (∀ l s, IsGuardedCoS2Reachable (canonicalPairing n) (orderedAllGuard n) l s →
        l < 2 * n ∧ s.visited.card = l + 1 ∧ s.head ∈ s.visited ∧ (s.visited, s.head) ∈ S) ∧
      S.card ≤ 4 * 2 ^ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, fun l s hr ↦ by obtain ⟨hlt, _⟩ := isGuardedCoS2Reachable_orderedAll_inv hr; omega,
      by simp⟩
  · let T := (Σ k₀ : Fin n, Fin (k₀.val + 1) → Bool) ⊕
        (Σ k₀ : Fin n, Σ i : Fin (k₀.val + 1), Fin (k₀.val - i.val) → Bool)
    let f : T → Finset (Fin (2 * n)) × Fin (2 * n) := fun t ↦ match t with
      | Sum.inl ⟨k₀, mask⟩ => (Finset.univ.filter (fun x : Fin (2 * n) ↦
          if x.val < n then x.val ≤ k₀.val
          else if hlt : x.val - n < k₀.val + 1 then mask ⟨x.val - n, hlt⟩ = true else False),
          ⟨0, by omega⟩)
      | Sum.inr ⟨k₀, i, mask⟩ => (Finset.univ.filter (fun x : Fin (2 * n) ↦
          if x.val < n then x.val ≤ k₀.val else if hle : x.val - n ≤ i.val then True
          else if hlt : x.val - n < k₀.val + 1 then
            mask ⟨x.val - n - (i.val + 1), by have := i.isLt; omega⟩ = true else False),
          ⟨i.val + n, by omega⟩)
    refine ⟨Finset.univ.image f, fun l s hr ↦ ?_, ?_⟩
    · obtain ⟨hlt, hcard, hhead, k, hk1, hkn, hlow, hup, hhead_inv⟩ :=
        isGuardedCoS2Reachable_orderedAll_inv hr
      have hlo_iff : ∀ x : Fin (2 * n), ∀ hx : x.val < n, x.val ≤ k - 1 ↔ x ∈ s.visited :=
        fun x hx ↦ by
          rw [← (Fin.ext rfl : (⟨(⟨x.val, hx⟩ : Fin n).val, by omega⟩ : Fin (2 * n)) = x),
            hlow ⟨x.val, hx⟩]; dsimp; omega
      rcases hhead_inv with h0 | ⟨i, hik, hi_eq, hi_all⟩
      · refine ⟨hlt, hcard, hhead, Finset.mem_image.mpr ⟨Sum.inl ⟨⟨k - 1, by omega⟩,
          fun j ↦ decide (⟨j.val + n, by omega⟩ ∈ s.visited)⟩, Finset.mem_univ _, ?_⟩⟩
        dsimp only [f]; refine Prod.ext (Finset.ext fun x ↦ ?_) (Fin.ext (by simp [h0]))
        have hxn := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hx hlt_x
        · exact hlo_iff x hx
        · rw [(Fin.ext (by dsimp; omega) : (⟨x.val - n + n, by omega⟩ : Fin (2 * n)) = x)]; simp
        · exact ⟨False.elim, orderedAll_out_of_range hup hx (by omega)⟩
      · refine ⟨hlt, hcard, hhead, Finset.mem_image.mpr ⟨Sum.inr ⟨⟨k - 1, by omega⟩,
          ⟨i.val, by dsimp; omega⟩, fun r ↦ decide (⟨r.val + i.val + 1 + n, by
            have := r.isLt; dsimp only at this; omega⟩ ∈ s.visited)⟩, Finset.mem_univ _, ?_⟩⟩
        dsimp only [f]; refine Prod.ext (Finset.ext fun x ↦ ?_) (Fin.ext (by dsimp; simp [hi_eq]))
        have hxn := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hx hle_x hlt_x
        · exact hlo_iff x hx
        · exact ⟨fun _ ↦ (Fin.ext (by dsimp; omega) :
              (⟨(⟨x.val - n, by omega⟩ : Fin n).val + n, by omega⟩ : Fin (2 * n)) = x) ▸
              hi_all ⟨x.val - n, by omega⟩ hle_x, fun _ ↦ trivial⟩
        · rw [(Fin.ext (by dsimp; omega) :
              (⟨x.val - n - (i.val + 1) + i.val + 1 + n, by omega⟩ : Fin (2 * n)) = x)]; simp
        · exact ⟨False.elim, orderedAll_out_of_range hup hx (by omega)⟩
    · have hsum_le : (∑ k₀ : Fin n, 2 ^ (k₀.val + 1)) ≤ 2 * 2 ^ n := by
        have hmul : (∑ k₀ : Fin n, 2 ^ (k₀.val + 1)) = 2 * ∑ k₀ : Fin n, 2 ^ k₀.val := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have := sum_pow_two_fin n; omega
      have hcard_l : Fintype.card (Σ k₀ : Fin n, Fin (k₀.val + 1) → Bool) ≤ 2 * 2 ^ n := by
        simpa [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          using hsum_le
      have hcard_r : Fintype.card
          (Σ k₀ : Fin n, Σ i : Fin (k₀.val + 1), Fin (k₀.val - i.val) → Bool) ≤ 2 * 2 ^ n := by
        simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        refine (Finset.sum_le_sum fun k₀ _ ↦ ?_).trans hsum_le
        let rev : Fin (k₀.val + 1) ≃ Fin (k₀.val + 1) :=
          ⟨Fin.rev, Fin.rev, Fin.rev_involutive, Fin.rev_involutive⟩
        have h1 : (∑ i : Fin (k₀.val + 1), 2 ^ (k₀.val - i.val)) =
            ∑ i : Fin (k₀.val + 1), 2 ^ (rev i).val := Finset.sum_congr rfl fun i _ ↦ by
          change 2 ^ (k₀.val - i.val) = 2 ^ (Fin.rev i).val; rw [Fin.val_rev]; congr 1; omega
        rw [h1, Equiv.sum_comp rev (fun i : Fin (k₀.val + 1) ↦ 2 ^ i.val)]
        have := sum_pow_two_fin (k₀.val + 1); omega
      exact Finset.card_image_le.trans <| by rw [Finset.card_univ, Fintype.card_sum]; omega

/-- Total reachable `(level, state)` pairs across all `2 * n` levels of `cos2OrderedAllGraph` is
at most `8 * n * 2 ^ n` (`O(n 2^n)` nodes). -/
theorem cos2OrderedAll_reachable_nodes_le (n : ℕ) :
    (Finset.univ.filter (fun p : Fin (2 * n) × CoS2State n ↦
      IsGuardedCoS2Reachable (canonicalPairing n) (orderedAllGuard n) p.1.val p.2)).card ≤
      8 * n * 2 ^ n := by
  obtain ⟨S, hS_inv, hS_card⟩ := orderedAll_reachable_set_exists n
  have hle := guardedCoS2_nodes_le
    (IsGuardedCoS2Reachable (canonicalPairing n) (orderedAllGuard n)) S
    (fun l s hr ↦ let ⟨h1, h2, _, h4⟩ := hS_inv l s hr; ⟨h1, h2, h4⟩)
  nlinarith [hS_card]

/-- Total nonzero directed edges from reachable nodes across all `2 * n` levels of
`cos2OrderedAllGraph n N g` is at most `16 * n ^ 2 * 2 ^ n` (`O(n^2 2^n)` operations,
`main.tex:128`, `Fig_FLOP_orderedV.pdf`). -/
theorem cos2OrderedAll_reachable_edges_le (n N : ℕ) {R : Type*} [CommRing R] [DecidableEq R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (Finset.univ.filter (fun e : Fin (2 * n) × CoS2Node n × CoS2Node n ↦
      (∃ s, e.2.1 = some s ∧
        IsGuardedCoS2Reachable (canonicalPairing n) (orderedAllGuard n) e.1.val s) ∧
        (cos2OrderedAllGraph n N g).weight e.1 e.2.1 e.2.2 ≠ 0)).card ≤
      16 * n ^ 2 * 2 ^ n := by
  obtain ⟨S, hS_inv, hS_card⟩ := orderedAll_reachable_set_exists n
  calc _ ≤ S.card * (2 * n) * (2 * n) := by
        simpa [cos2OrderedAllGraph_def] using guardedCoS2_edges_le (canonicalPairing n)
          (orderedAllGuard n) N g (IsGuardedCoS2Reachable (canonicalPairing n) (orderedAllGuard n))
          S hS_inv
    _ ≤ 16 * n ^ 2 * 2 ^ n := by nlinarith [hS_card]

/-! ### Part 3: `Hyperoctahedral (n - 1)` Orbit Bijection on `stabZeroHom n` -/

/-- Selects `(canonicalPairing n).bar u` for the first-appearing vertex `u` in `hist` whose
partner is not yet in `hist`. -/
def nh_all (n : ℕ) (hist : List (Fin (2 * n))) : Option (Fin (2 * n)) :=
  (hist.find? (fun u ↦ decide ((canonicalPairing n).bar u ∉ hist))).map (canonicalPairing n).bar

theorem nh_all_def (n : ℕ) (hist : List (Fin (2 * n))) :
    nh_all n hist =
      (hist.find? (fun u ↦ decide ((canonicalPairing n).bar u ∉ hist))).map
        (canonicalPairing n).bar := by rfl

private theorem nh_all_valid {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))}
    (hconn : IsConnectedPerm (canonicalPairing n) σ) :
    ∀ hist : List (Fin (2 * n)), hist ≠ [] → hist.Nodup → hist.toFinset ≠ Finset.univ →
      (∀ x, x ∈ hist ↔ σ x ∈ hist) → ∃ a, nh_all n hist = some a ∧ a ∉ hist := by
  intro hist hne _ huniv hclosed
  obtain ⟨u, hu, hbu⟩ := exists_cut_of_connected (canonicalPairing n) hconn
    ⟨_, List.mem_toFinset.mpr (List.head_mem hne)⟩ huniv
    (fun x ↦ by simpa [List.mem_toFinset] using hclosed x)
  have hsome : (hist.find? (fun w ↦ decide ((canonicalPairing n).bar w ∉ hist))).isSome = true :=
    List.find?_isSome.mpr ⟨u, List.mem_toFinset.mp hu,
      by simp only [decide_eq_true_eq]; exact List.mem_toFinset.not.mp hbu⟩
  obtain ⟨u₀, hu₀⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨(canonicalPairing n).bar u₀, by rw [nh_all_def, hu₀]; rfl,
    of_decide_eq_true (List.find?_eq_some_iff_append.mp hu₀).1⟩

private lemma flatten_map_map' {α β : Type*} (f : α → β) :
    ∀ cs : List (List α), (cs.map (List.map f)).flatten = cs.flatten.map f
  | [] => rfl
  | _ :: _ => by simp only [List.map_cons, List.flatten_cons, List.map_append, flatten_map_map' f]

private def firstPos {n : ℕ} (l : List (Fin (2 * n))) (p : Fin n) : ℕ :=
  min (l.idxOf ⟨p.val, by omega⟩) (l.idxOf ⟨p.val + n, by omega⟩)

private def fstVert {n : ℕ} (l : List (Fin (2 * n))) (p : Fin n) : Fin (2 * n) :=
  if l.idxOf ⟨p.val, by omega⟩ ≤ l.idxOf ⟨p.val + n, by omega⟩ then ⟨p.val, by omega⟩
  else ⟨p.val + n, by omega⟩

private def sndVert {n : ℕ} (l : List (Fin (2 * n))) (p : Fin n) : Fin (2 * n) :=
  (canonicalPairing n).bar (fstVert l p)

private lemma idxOf_fstVert {n : ℕ} (l : List (Fin (2 * n))) (p : Fin n) :
    l.idxOf (fstVert l p) = firstPos l p := by dsimp only [fstVert, firstPos]; split_ifs <;> omega

private lemma fstVert_eq_pair {n : ℕ} (l : List (Fin (2 * n))) (p : Fin n) :
    ((vertexProdEquiv n).symm (fstVert l p)).1 = p := by
  dsimp only [fstVert]; split_ifs
  · rw [vertexProdEquiv_symm_lt p.isLt]
  · rw [vertexProdEquiv_symm_ge (Nat.le_add_left n p.val)]; ext; simp

private lemma idxOf_fstVert_lt_sndVert {n : ℕ} {l : List (Fin (2 * n))}
    (huniv : ∀ x, x ∈ l) (p : Fin n) : l.idxOf (fstVert l p) < l.idxOf (sndVert l p) := by
  have hne : (⟨p.val, by omega⟩ : Fin (2 * n)) ≠ ⟨p.val + n, by omega⟩ :=
    Fin.ext_iff.not.mpr (by dsimp; omega)
  have hidx_ne : l.idxOf ⟨p.val, by omega⟩ ≠ l.idxOf ⟨p.val + n, by omega⟩ :=
    fun heq ↦ hne ((List.idxOf_inj (huniv _)).mp heq)
  have h1 : (canonicalPairing n).bar ⟨p.val, by omega⟩ = ⟨p.val + n, by omega⟩ :=
    Fin.ext (canonicalPairing_bar_lt _ p.isLt)
  have h2 : (canonicalPairing n).bar ⟨p.val + n, by omega⟩ = ⟨p.val, by omega⟩ :=
    Fin.ext (by
      simpa using canonicalPairing_bar_ge ⟨p.val + n, by omega⟩ (Nat.le_add_left n p.val))
  dsimp only [sndVert, fstVert]; split_ifs with h <;> [rw [h1]; rw [h2]] <;> omega

private lemma firstPos_injective {n : ℕ} {l : List (Fin (2 * n))} (huniv : ∀ x, x ∈ l) :
    Function.Injective (firstPos l) := fun p q h ↦ by
  rw [← idxOf_fstVert l p, ← idxOf_fstVert l q] at h
  simpa [fstVert_eq_pair] using congrArg (fun x ↦ ((vertexProdEquiv n).symm x).1)
    ((List.idxOf_inj (huniv (fstVert l p))).mp h)

private lemma firstPos_zero {n : ℕ} (hn : 0 < n) {l : List (Fin (2 * n))}
    (hl0 : l.idxOf ⟨0, by omega⟩ = 0) :
    firstPos l ⟨0, hn⟩ = 0 ∧ fstVert l ⟨0, hn⟩ = ⟨0, by omega⟩ :=
  ⟨by dsimp only [firstPos]; simp [hl0], by dsimp only [fstVert]; simp [hl0]⟩

private def rankFun {n : ℕ} (l : List (Fin (2 * n))) (p : Fin n) : Fin n :=
  ⟨(Finset.univ.filter (fun q : Fin n ↦ firstPos l q < firstPos l p)).card,
    (Finset.card_lt_card (lt_iff_le_not_ge.mpr ⟨Finset.subset_univ _, fun h ↦
      Nat.lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ p))).2⟩)).trans_eq (by simp)⟩

private lemma rankFun_lt_of_lt {n : ℕ} (l : List (Fin (2 * n))) {p q : Fin n}
    (hpq : firstPos l p < firstPos l q) : (rankFun l p).val < (rankFun l q).val := by
  dsimp only [rankFun]
  exact Finset.card_lt_card (lt_iff_le_not_ge.mpr
    ⟨fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans hpq⟩,
     fun hsub ↦ Nat.lt_irrefl _
       (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq⟩))).2⟩)

private noncomputable def rankEquiv {n : ℕ} {l : List (Fin (2 * n))} (huniv : ∀ x, x ∈ l) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (rankFun l) ((Fintype.bijective_iff_injective_and_card (rankFun l)).mpr ⟨by
    intro p q h; rcases Nat.lt_trichotomy (firstPos l p) (firstPos l q) with h1 | h2 | h3
    · exact absurd (congrArg Fin.val h) (Nat.ne_of_lt (rankFun_lt_of_lt l h1))
    · exact firstPos_injective huniv h2
    · exact absurd (congrArg Fin.val h.symm) (Nat.ne_of_lt (rankFun_lt_of_lt l h3)), rfl⟩)

private lemma rankEquiv_lt_iff {n : ℕ} {l : List (Fin (2 * n))} (huniv : ∀ x, x ∈ l)
    (p q : Fin n) :
    (rankEquiv huniv p).val < (rankEquiv huniv q).val ↔ firstPos l p < firstPos l q := by
  constructor
  · intro h; rcases Nat.lt_trichotomy (firstPos l p) (firstPos l q) with h1 | h2 | h3
    · exact h1
    · rw [firstPos_injective huniv h2] at h; exact (lt_irrefl _ h).elim
    · exact absurd (rankFun_lt_of_lt l h3) (not_lt_of_gt h)
  · exact rankFun_lt_of_lt l

private lemma rankEquiv_zero {n : ℕ} (hn : 0 < n) {l : List (Fin (2 * n))} (huniv : ∀ x, x ∈ l)
    (hl0 : l.idxOf ⟨0, by omega⟩ = 0) : rankEquiv huniv ⟨0, hn⟩ = ⟨0, hn⟩ := by
  ext; change (rankFun l ⟨0, hn⟩).val = 0; simp [rankFun, (firstPos_zero hn hl0).1]

private lemma restrictPerm_ne_zero {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    (h0 : π ⟨0, hn⟩ = ⟨0, hn⟩) (j : Fin (n - 1)) : (π ⟨j.val + 1, by omega⟩).val ≠ 0 :=
  fun h ↦ by have := congrArg Fin.val (π.injective ((Fin.ext h).trans h0.symm)); simp at this

private def restrictPerm {n : ℕ} (hn : 0 < n) (ρ : Equiv.Perm (Fin n))
    (h0 : ρ ⟨0, hn⟩ = ⟨0, hn⟩) : Equiv.Perm (Fin (n - 1)) where
  toFun j := ⟨(ρ ⟨j.val + 1, by omega⟩).val - 1, by
    have := restrictPerm_ne_zero hn ρ h0 j; have := (ρ ⟨j.val + 1, by omega⟩).isLt; omega⟩
  invFun j := ⟨(ρ.symm ⟨j.val + 1, by omega⟩).val - 1, by
    have := restrictPerm_ne_zero hn ρ.symm ((Equiv.symm_apply_eq ρ).mpr h0.symm) j
    have := (ρ.symm ⟨j.val + 1, by omega⟩).isLt; omega⟩
  left_inv j := Fin.ext (by
    have hnz := restrictPerm_ne_zero hn ρ h0 j
    have heq : (⟨(ρ ⟨j.val + 1, by omega⟩).val - 1 + 1, by
        have := (ρ ⟨j.val + 1, by omega⟩).isLt; omega⟩ : Fin n) = ρ ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    dsimp; rw [heq, Equiv.symm_apply_apply]; rfl)
  right_inv j := Fin.ext (by
    have hnz := restrictPerm_ne_zero hn ρ.symm ((Equiv.symm_apply_eq ρ).mpr h0.symm) j
    have heq : (⟨(ρ.symm ⟨j.val + 1, by omega⟩).val - 1 + 1, by
        have := (ρ.symm ⟨j.val + 1, by omega⟩).isLt; omega⟩ : Fin n) =
        ρ.symm ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp; rw [heq, Equiv.apply_symm_apply]; rfl)

private lemma orderedAll_bridge {n : ℕ} {l : List (Fin (2 * n))} (hnd : l.Nodup)
    (ρ : Equiv.Perm (Fin n))
    (hrk : ∀ p q : Fin n, (ρ p).val < (ρ q).val ↔ firstPos l p < firstPos l q)
    (φ : Equiv.Perm (Fin (2 * n)))
    (hbar_φ : ∀ x, φ ((canonicalPairing n).bar x) = (canonicalPairing n).bar (φ x))
    (hφ_fst : ∀ p : Fin n, φ (fstVert l p) = ⟨(ρ p).val, by omega⟩) :
    ∀ p c ds, l = p ++ c ++ ds → p ≠ [] → ∀ hc : c ≠ [], nh_all n p = some (c.head hc) →
      cos2NextHead? (canonicalPairing n) (p.map φ).toFinset = some (φ (c.head hc)) := by
  intro p c ds hl_eq _ hc hnh
  dsimp only [nh_all] at hnh
  cases hfd : p.find? (fun w ↦ decide ((canonicalPairing n).bar w ∉ p)) with
  | none => rw [hfd] at hnh; simp at hnh
  | some u =>
    rw [hfd] at hnh
    have hu_bar : (canonicalPairing n).bar u = c.head hc := Option.some.inj (by simpa using hnh)
    obtain ⟨hbu_true, as, bs, hp_split, has⟩ := List.find?_eq_some_iff_append.mp hfd
    have hbu_not : (canonicalPairing n).bar u ∉ p := of_decide_eq_true hbu_true
    have hu_mem : u ∈ p := by rw [hp_split]; simp
    have hp_nd : p.Nodup := (List.nodup_append.mp (by rwa [hl_eq, List.append_assoc] at hnd)).1
    have hl_app : l = p ++ (c ++ ds) := by simpa [List.append_assoc] using hl_eq
    have hpref_fst : ∀ x ∈ p, (canonicalPairing n).bar x ∉ p →
        ∃ q : Fin n, x = fstVert l q ∧ l.idxOf x = firstPos l q ∧
          φ x = ⟨(ρ q).val, by omega⟩ := fun x hx hbx ↦ by
      let q : Fin n := ((vertexProdEquiv n).symm x).1
      have hlt_idx : l.idxOf x < l.idxOf ((canonicalPairing n).bar x) := by
        rw [hl_app, List.idxOf_append, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h hbx]
        exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hx) (Nat.le_add_left _ _)
      have hx_fst : x = fstVert l q := by
        dsimp only [fstVert]; split_ifs with hle <;> rcases Nat.lt_or_ge x.val n with hn | hn
        · exact Fin.ext (by simp [q, hn])
        · have hq : q = ⟨x.val - n, by omega⟩ := by simp [q, hn]
          rw [show (⟨q.val, by omega⟩ : Fin (2 * n)) = (canonicalPairing n).bar x from
              Fin.ext (by simp [hq, canonicalPairing_bar_ge x hn]),
            show (⟨q.val + n, by omega⟩ : Fin (2 * n)) = x from
              Fin.ext (by simp [hq]; omega)] at hle
          omega
        · have hq : q = ⟨x.val, hn⟩ := by simp [q, hn]
          rw [show (⟨q.val, by omega⟩ : Fin (2 * n)) = x from Fin.ext (by simp [hq]),
            show (⟨q.val + n, by omega⟩ : Fin (2 * n)) = (canonicalPairing n).bar x from
              Fin.ext (by simp [hq, canonicalPairing_bar_lt x hn])] at hle
          omega
        · exact Fin.ext (by simp [q, hn])
      exact ⟨q, hx_fst, by rw [hx_fst, idxOf_fstVert], by rw [hx_fst, hφ_fst]⟩
    obtain ⟨_, _, hidx_u, hφ_u⟩ := hpref_fst u hu_mem hbu_not
    have hbar_c : (canonicalPairing n).bar (φ (c.head hc)) = φ u := by
      rw [← hu_bar, hbar_φ, Pairing.bar_bar]
    refine (cos2NextHead?_eq_some_iff _ _ _).mpr ⟨?_, ?_, ?_⟩
    · rw [List.mem_toFinset, List.mem_map]
      rintro ⟨y, hy, hy_eq⟩; exact hbu_not (hu_bar ▸ φ.injective hy_eq ▸ hy)
    · exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨u, hu_mem, by rw [← hu_bar, hbar_φ, Pairing.bar_bar]⟩)
    · intro w' hw' hbw'; rw [List.mem_toFinset, List.mem_map] at hw' hbw'
      obtain ⟨w, hw_mem, rfl⟩ := hw'
      have hbw_not : (canonicalPairing n).bar w ∉ p := fun h ↦ hbw' ⟨_, h, hbar_φ w⟩
      obtain ⟨_, _, hidx_w, hφ_w⟩ := hpref_fst w hw_mem hbw_not
      rw [hbar_c]
      have hw_cases : w = u ∨ w ∈ bs := by
        have hw_split := hp_split ▸ hw_mem; rw [List.mem_append, List.mem_cons] at hw_split
        exact hw_split.elim (fun h ↦ (hbw_not (by simpa using has w h)).elim) id
      rcases hw_cases with rfl | hw_bs
      · exact le_rfl
      · have hnd_p := List.nodup_append.mp (hp_split ▸ hp_nd)
        have hu_na : u ∉ as := fun hu_as ↦ hnd_p.2.2 u hu_as u (List.mem_cons_self ..) rfl
        have hne_wu : w ≠ u := fun hwu ↦ (List.nodup_cons.mp hnd_p.2.1).1 (hwu ▸ hw_bs)
        have hp_u : p.idxOf u = as.length := by
          rw [hp_split, List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h hu_na,
            List.idxOf_cons_self, zero_add]
        have hp_w : p.idxOf w = as.length + (bs.idxOf w + 1) := by
          rw [hp_split, List.idxOf_append, ite_eq_right_iff.mpr fun h ↦
            absurd h (fun hw_as ↦ hbw_not (by simpa using has w hw_as)),
            List.idxOf_cons_ne _ hne_wu.symm]; omega
        have hlt_uw : l.idxOf u < l.idxOf w := by
          rw [hl_app, List.idxOf_append, ite_eq_left_iff.mpr fun h ↦ absurd hu_mem h,
            List.idxOf_append, ite_eq_left_iff.mpr fun h ↦ absurd hw_mem h]; omega
        rw [hidx_u, hidx_w, ← hrk] at hlt_uw
        change (φ u).val ≤ (φ w).val; rw [hφ_u, hφ_w]; exact Nat.le_of_lt hlt_uw

private theorem orderedAll_exists (n : ℕ) (σ : Equiv.Perm (Fin (2 * n)))
    (hconn : IsConnectedPerm (canonicalPairing n) σ) :
    ∃ b : Hyperoctahedral (n - 1), OrderedAllP n (hyperoctahedralConj (stabZeroHom n b) σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, ?_⟩
    rw [map_one, hyperoctahedralConj_one, orderedAllP_iff, prefixOrderedEnds_iff,
      prefixOrderedVerts_iff]
    exact ⟨fun j hj ↦ by simp at hj, fun j hj ↦ by simp at hj⟩
  · set c₀ := permOrbitCycle σ ⟨0, by omega⟩
    set l := (c₀ :: buildCyclesWith σ (nh_all n) c₀).flatten
    obtain ⟨_, hnd_all, huniv_all, _, _⟩ :=
      buildCyclesWith_full hn σ (nh_all n) (nh_all_valid hconn)
    have hl0 : l.idxOf ⟨0, by omega⟩ = 0 := by
      obtain ⟨a, c₀', hc₀⟩ := List.exists_cons_of_ne_nil (permOrbitCycle_ne_nil σ ⟨0, by omega⟩)
      have ha : a = ⟨0, by omega⟩ := by simpa [c₀, hc₀] using permOrbitCycle_head σ ⟨0, by omega⟩
      have hl_cons : l = ⟨0, by omega⟩ :: (c₀' ++ (buildCyclesWith σ (nh_all n) c₀).flatten) := by
        dsimp only [l, c₀]; rw [hc₀, ha, List.flatten_cons, List.cons_append]
      rw [hl_cons, List.idxOf_cons_self]
    let ρ := rankEquiv huniv_all
    have hρ0 : ρ ⟨0, hn⟩ = ⟨0, hn⟩ := rankEquiv_zero hn huniv_all hl0
    let b : Hyperoctahedral (n - 1) :=
      ⟨fun k ↦ let p := ρ.symm ⟨k.val + 1, by omega⟩
        if l.idxOf ⟨p.val, by omega⟩ ≤ l.idxOf ⟨p.val + n, by omega⟩ then 1
        else Equiv.swap false true, restrictPerm hn ρ hρ0⟩
    let φ := hyperoctahedralVertAction n (stabZeroHom n b)
    have hφ_fst : ∀ p : Fin n, φ (fstVert l p) = ⟨(ρ p).val, by omega⟩ := fun p ↦ by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le p.val) with hp0 | hp_pos
      · have hp_eq : p = ⟨0, hn⟩ := Fin.ext hp0.symm; subst hp_eq
        rw [(firstPos_zero hn hl0).2, (Fin.ext (show (ρ ⟨0, hn⟩).val = 0 from
          congrArg Fin.val hρ0) : (⟨(ρ ⟨0, hn⟩).val, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩)]
        exact hyperoctahedralVertAction_stabZeroHom_zero hn b
      · let j : Fin (n - 1) := ⟨p.val - 1, by omega⟩
        have hj_eq : (⟨j.val + 1, by omega⟩ : Fin n) = p := Fin.ext (by dsimp [j]; omega)
        have hρp_pos : 0 < (ρ p).val := Nat.pos_of_ne_zero (by
          have hne := restrictPerm_ne_zero hn ρ hρ0 j; rwa [hj_eq] at hne)
        let k : Fin (n - 1) := ⟨(ρ p).val - 1, by omega⟩
        have hk_eq : (⟨k.val + 1, by omega⟩ : Fin n) = ρ p := Fin.ext (by dsimp [k]; omega)
        have hright : (stabZeroHom n b).right p = ρ p := by
          rw [← hj_eq, stabZeroHom_right_succ hn b j]
          exact Fin.ext (by simp [b, restrictPerm, hj_eq]; omega)
        have hleft : (stabZeroHom n b).left (ρ p) =
            if l.idxOf ⟨p.val, by omega⟩ ≤ l.idxOf ⟨p.val + n, by omega⟩ then 1
            else Equiv.swap false true := by
          rw [← hk_eq, stabZeroHom_left_succ hn b k]
          dsimp only [b]; simp only [hk_eq, Equiv.symm_apply_apply]
        dsimp only [fstVert]; split_ifs with hle
        · rw [← vertexProdEquiv_false p, hyperoctahedralVertAction_apply, hright, hleft]
          simp only [hle, ↓reduceIte, Equiv.Perm.coe_one, id_eq, vertexProdEquiv_false]
        · rw [← vertexProdEquiv_true p, hyperoctahedralVertAction_apply, hright, hleft]
          simp only [hle, ↓reduceIte, Equiv.swap_apply_right, vertexProdEquiv_false]
    have hφ_snd : ∀ p : Fin n, φ (sndVert l p) = ⟨(ρ p).val + n, by omega⟩ := fun p ↦ by
      dsimp only [sndVert, φ]; rw [hyperoctahedralVertAction_bar, hφ_fst p]
      exact Fin.ext (canonicalPairing_bar_lt ⟨(ρ p).val, by omega⟩ (ρ p).isLt)
    have hcos := cos2WalkCycles_conj_map hn (nh_all n) (nh_all_valid hconn) (stabZeroHom n b)
      (hyperoctahedralVertAction_stabZeroHom_zero hn b) (orderedAll_bridge hnd_all ρ
        (rankEquiv_lt_iff huniv_all) φ (hyperoctahedralVertAction_bar n (stabZeroHom n b)) hφ_fst)
    have hl_map : (cos2WalkCycles n (hyperoctahedralConj (stabZeroHom n b) σ)).flatten =
        l.map φ := by rw [hcos, flatten_map_map']
    refine ⟨b, ?_⟩
    rw [orderedAllP_iff, hl_map, prefixOrderedEnds_iff, prefixOrderedVerts_iff]
    have hρ (x : Fin n) : (ρ (ρ.symm x)).val = x.val :=
      congrArg Fin.val (Equiv.apply_symm_apply ρ x)
    refine ⟨fun j hj hge ↦ ?_, fun j hj hlt ↦ ?_⟩
    · rw [List.length_map] at hj; simp only [List.getElem_map] at hge ⊢; rw [← List.map_take]
      let i : Fin n := ⟨(φ l[j]).val - n, by have := (φ l[j]).isLt; omega⟩
      have hlj : l[j] = sndVert l (ρ.symm i) := φ.injective (Fin.ext (by
        rw [hφ_snd]; change (φ l[j]).val = (ρ (ρ.symm i)).val + n
        rw [hρ i]; dsimp only [i]; omega))
      have hj_eq : j = l.idxOf (sndVert l (ρ.symm i)) :=
        hlj ▸ (hnd_all.idxOf_getElem j hj : l.idxOf l[j] = j).symm
      exact List.mem_map.mpr ⟨fstVert l (ρ.symm i),
        (mem_take_iff_idxOf_lt hnd_all (huniv_all _) j).mpr
          (hj_eq ▸ idxOf_fstVert_lt_sndVert huniv_all (ρ.symm i)),
        Fin.ext (by rw [hφ_fst]; dsimp; exact hρ i)⟩
    · rw [List.length_map] at hj; simp only [List.getElem_map] at hlt ⊢
      by_cases hj0 : (φ l[j]).val = 0
      · exact Or.inl hj0
      · right; rw [← List.map_take]; let r : Fin n := ⟨(φ l[j]).val, hlt⟩
        let r₁ : Fin n := ⟨r.val - 1, by omega⟩
        have hlj : l[j] = fstVert l (ρ.symm r) := φ.injective (Fin.ext (by
          rw [hφ_fst]; change (φ l[j]).val = (ρ (ρ.symm r)).val; rw [hρ r]))
        have hj_eq : j = l.idxOf (fstVert l (ρ.symm r)) :=
          hlj ▸ (hnd_all.idxOf_getElem j hj : l.idxOf l[j] = j).symm
        exact List.mem_map.mpr ⟨fstVert l (ρ.symm r₁),
          (mem_take_iff_idxOf_lt hnd_all (huniv_all _) j).mpr (by
            rw [idxOf_fstVert, hj_eq, idxOf_fstVert]
            exact (rankEquiv_lt_iff huniv_all (ρ.symm r₁) (ρ.symm r)).mp
              (by rw [hρ r₁, hρ r]; dsimp [r₁, r]; omega)),
          Fin.ext (by rw [hφ_fst]; dsimp; exact hρ r₁)⟩

private theorem orderedAll_unique {n : ℕ} (b : Hyperoctahedral (n - 1))
    (σ : Equiv.Perm (Fin (2 * n))) (hconn : IsConnectedPerm (canonicalPairing n) σ)
    (hord₁ : OrderedAllP n σ) (hord₂ : OrderedAllP n (hyperoctahedralConj (stabZeroHom n b) σ)) :
    b = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Hyperoctahedral (0 - 1)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Hyperoctahedral.card_eq]; simp)
    exact Subsingleton.elim b 1
  · let φ := hyperoctahedralVertAction n (stabZeroHom n b)
    have hconn₂ := (isConnectedPerm_hyperoctahedralConj (stabZeroHom n b) σ).mpr hconn
    have hbar := hyperoctahedralVertAction_bar n (stabZeroHom n b)
    have hφ0 := hyperoctahedralVertAction_stabZeroHom_zero hn b
    have hconj : hyperoctahedralConj (stabZeroHom n b) σ = φ * σ * φ⁻¹ := Equiv.ext fun y ↦ by
      simpa [φ] using hyperoctahedralConj_apply (stabZeroHom n b) σ (φ⁻¹ y)
    rw [orderedAllP_iff] at hord₁ hord₂
    obtain ⟨hcan₁, huniv₁, _⟩ := cos2WalkCycles_spec hn hconn
    obtain ⟨hcan₂, huniv₂, _⟩ := cos2WalkCycles_spec hn hconn₂
    have hφ_eq := lockstep_prefix hn hconn hconn₂ φ hbar hφ0 hconj fun k _ hk₁ hk₂
      hpref hfix heq2 hnot1 hnot2 ↦ by
      set l₁ := (cos2WalkCycles n σ).flatten
      set l₂ := (cos2WalkCycles n (hyperoctahedralConj (stabZeroHom n b) σ)).flatten
      have hnd₁ := hcan₁.nodup_flatten; have hnd₂ := hcan₂.nodup_flatten
      set v₁ := l₁[k + 1]; set v₂ := l₂[k + 1]
      have hbar_lo : ∀ v : Fin (2 * n), n ≤ v.val →
          (canonicalPairing n).bar ⟨v.val - n, by have := v.isLt; omega⟩ = v := fun v hv ↦
        Fin.ext (by
          rw [canonicalPairing_bar_lt _ (by dsimp; have := v.isLt; omega)]; dsimp; omega)
      rcases Nat.lt_or_ge v₁.val n with hv₁_lt | hv₁_ge
      · rcases Nat.lt_or_ge v₂.val n with hv₂_lt | hv₂_ge
        · rcases Nat.lt_trichotomy v₁.val v₂.val with h12 | heq | h21
          · obtain ⟨_, hidx_lt⟩ := prefixOrderedVerts_idxOf_lt hnd₂ hord₂.2 h12 hv₂_lt (huniv₂ v₂)
            rw [hnd₂.idxOf_getElem (k + 1) hk₂] at hidx_lt
            exact absurd
              (hpref ▸ (mem_take_iff_idxOf_lt hnd₂ (huniv₂ v₁) (k + 1)).mpr hidx_lt) hnot1
          · exact heq2.symm.trans (Fin.ext heq.symm)
          · obtain ⟨_, hidx_lt⟩ := prefixOrderedVerts_idxOf_lt hnd₁ hord₁.2 h21 hv₁_lt (huniv₁ v₁)
            rw [hnd₁.idxOf_getElem (k + 1) hk₁] at hidx_lt
            exact absurd
              (hpref ▸ (mem_take_iff_idxOf_lt hnd₁ (huniv₁ v₂) (k + 1)).mpr hidx_lt) hnot2
        · exfalso
          have hφ_hi :
              φ ((canonicalPairing n).bar ⟨v₂.val - n, by have := v₂.isLt; omega⟩) = v₂ := by
            rw [hbar, hfix _ (hpref ▸ (prefixOrderedEnds_iff _ _).mp hord₂.1 (k + 1) hk₂ hv₂_ge),
              hbar_lo v₂ hv₂_ge]
          have hv_eq := φ.injective (heq2.symm.trans hφ_hi.symm)
          rw [hv_eq, hbar_lo v₂ hv₂_ge] at hv₁_lt; omega
      · rw [← hbar_lo v₁ hv₁_ge, hbar,
          hfix _ ((prefixOrderedEnds_iff _ _).mp hord₁.1 (k + 1) hk₁ hv₁_ge)]
    exact stabZeroHom_injective n ((hyperoctahedralVertAction_injective n
      (hφ_eq.trans (map_one (hyperoctahedralVertAction n)).symm)).trans
      (map_one (stabZeroHom n)).symm)

/-- Canonical bijection between `Hyperoctahedral (n - 1)` orbits on connected permutations (fixing
vertex `0`) and fully vertex-ordered connected permutations (`OrderedAllP n`). -/
noncomputable def orderedAll_orbit_equiv (n : ℕ) :
    Quotient (connectedOrbitSetoid n (stabZeroHom n)) ≃
      {σ : Equiv.Perm (Fin (2 * n)) //
        IsConnectedPerm (canonicalPairing n) σ ∧ OrderedAllP n σ} :=
  orbit_equiv_of_free_unique n (stabZeroHom n) (OrderedAllP n) (orderedAll_exists n)
    (fun b σ hc h1 h2 ↦ orderedAll_unique b σ hc h1 h2)

/-- Exact orbit-factorization identity for `OrderedAllP n`: the number of connected permutations
equals `2 ^ (n - 1) * (n - 1)!` times the number of `OrderedAllP n` representatives, and for any
`stabZeroHom n`-invariant matrix `g`, `cos2Graph` equals `2 ^ (n - 1) * (n - 1)!` times
`cos2OrderedAllGraph`. -/
theorem orderedAll_card_and_sum (n : ℕ)
    [instC : DecidablePred (IsConnectedPerm (canonicalPairing n))]
    [DecidablePred (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedAllP n σ)] :
    (Finset.univ.filter (IsConnectedPerm (canonicalPairing n))).card =
      2 ^ (n - 1) * (n - 1).factorial *
        (Finset.univ.filter (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧
          OrderedAllP n σ)).card ∧
    (∀ (N : ℕ) {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      (∀ (b : Hyperoctahedral (n - 1)) x y,
        g (hyperoctahedralVertAction n (stabZeroHom n b) x)
          (hyperoctahedralVertAction n (stabZeroHom n b) y) = g x y) →
      (cos2Graph n (canonicalPairing n) N g).totalVal =
        ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : R) * (cos2OrderedAllGraph n N g).totalVal) := by
  let decOrd : DecidablePred (OrderedAllP n) := Classical.decPred _
  obtain ⟨hcard, hsum⟩ := @connectedPerms_card_and_sum_of_free_unique n (Hyperoctahedral (n - 1))
    _ _ (stabZeroHom n) (OrderedAllP n) instC decOrd (orderedAll_exists n)
    (fun b σ hc h1 h2 ↦ orderedAll_unique b σ hc h1 h2)
  rw [Hyperoctahedral.card_eq (n - 1)] at hcard hsum
  have hfilt : Finset.univ.filter
      (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedAllP n σ) =
      @Finset.filter _ (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedAllP n σ)
        (fun a ↦ @instDecidableAnd _ _ (instC a) (decOrd a)) Finset.univ := by ext σ; simp
  refine ⟨by rw [hfilt]; exact hcard, fun N R _ g hg ↦ ?_⟩
  rw [cos2Graph_eval_eq_connected_sum, cos2OrderedAllGraph_eval_eq_sum, hfilt]; exact hsum N g hg

/-! ### Part 4: Explicit `n = 2` Erratum on `main.tex:128` -/

private lemma perm4_eq_of_vals {σ τ : Equiv.Perm (Fin 4)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) (h3 : σ 3 = τ 3) : σ = τ :=
  Equiv.ext fun x ↦ by fin_cases x <;> first | exact h0 | exact h1 | exact h2 | exact h3

private lemma canonicalPairing2_bar_vals :
    (canonicalPairing 2).bar 0 = 2 ∧ (canonicalPairing 2).bar 2 = 0 ∧
    (canonicalPairing 2).bar 1 = 3 :=
  ⟨Fin.ext (canonicalPairing_bar_lt 0 (by decide)),
   Fin.ext (canonicalPairing_bar_ge 2 (by decide)),
   Fin.ext (canonicalPairing_bar_lt 1 (by decide))⟩

private lemma isConnectedPerm_two_iff (σ : Equiv.Perm (Fin (2 * 2))) :
    IsConnectedPerm (canonicalPairing 2) σ ↔
      ¬ ((σ 0 = 0 ∨ σ 0 = 2) ∧ (σ 2 = 0 ∨ σ 2 = 2)) := by
  obtain ⟨hb0, hb2, hb1⟩ := canonicalPairing2_bar_vals
  have h02 : permPairRel (canonicalPairing 2) σ 0 2 := hb0 ▸ permPairRel_bar 0
  have h13 : permPairRel (canonicalPairing 2) σ 1 3 := hb1 ▸ permPairRel_bar 1
  constructor
  · intro hconn ⟨h0, h2⟩
    let V : Finset (Fin 4) := {0, 2}
    have himg : V.image σ = V := Finset.eq_of_subset_of_card_le (by
      rintro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · rcases h0 with e | e <;> simp [V, e]
      · rcases Finset.mem_singleton.mp hx2 with rfl; rcases h2 with e | e <;> simp [V, e])
      (Finset.card_image_of_injective V σ.injective).ge
    obtain ⟨u, hu, hbu⟩ := exists_cut_of_connected (canonicalPairing 2) hconn
      (V := V) ⟨0, by decide⟩ (by decide) fun x ↦
      ⟨fun hx ↦ himg ▸ Finset.mem_image_of_mem σ hx, fun hσx ↦ by
        rw [← himg] at hσx; obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hσx
        exact σ.injective heq ▸ hy⟩
    rcases Finset.mem_insert.mp hu with rfl | hu2
    · exact hbu (by rw [hb0]; decide)
    · rcases Finset.mem_singleton.mp hu2 with rfl; exact hbu (by rw [hb2]; decide)
  · intro hnot; rw [isConnectedPerm_def]
    have h_fin4 (x : Fin 4) (h : ¬ (x = 0 ∨ x = 2)) : x = 1 ∨ x = 3 := by fin_cases x <;> simp_all
    obtain ⟨u, hu, hσu⟩ : ∃ u : Fin 4, (u = 0 ∨ u = 2) ∧ (σ u = 1 ∨ σ u = 3) := by
      by_cases h0 : σ 0 = 0 ∨ σ 0 = 2
      · exact ⟨2, Or.inr rfl, h_fin4 (σ 2) fun h ↦ hnot ⟨h0, h⟩⟩
      · exact ⟨0, Or.inl rfl, h_fin4 (σ 0) h0⟩
    have h0u : permPairRel (canonicalPairing 2) σ 0 u :=
      hu.elim (fun e ↦ e ▸ permPairRel_def .. ▸ Relation.EqvGen.refl _) (fun e ↦ e ▸ h02)
    have hσ1 : permPairRel (canonicalPairing 2) σ (σ u) 1 :=
      hσu.elim (fun e ↦ e ▸ permPairRel_def .. ▸ Relation.EqvGen.refl _)
        (fun e ↦ e ▸ permPairRel_symm h13)
    have hcross := permPairRel_trans h0u (permPairRel_trans (permPairRel_step rfl) hσ1)
    have h0all : ∀ z : Fin 4, permPairRel (canonicalPairing 2) σ 0 z := fun z ↦ by
      fin_cases z <;> first
        | exact permPairRel_def .. ▸ Relation.EqvGen.refl _
        | exact hcross | exact h02 | exact permPairRel_trans hcross h13
    exact fun x y ↦ permPairRel_trans (permPairRel_symm (h0all x)) (h0all y)

/-- At order `n = 2`, there are `10` connected permutations satisfying `OrderedAllP 2` (twice the
`5` `Hyperoctahedral 2`-orbits, because `|B_1| = 2` and `|IsConnectedPerm| = 20`). -/
theorem orderedAll_n2_card_eq_ten
    [instOrd : DecidablePred (fun σ : Equiv.Perm (Fin (2 * 2)) ↦
      IsConnectedPerm (canonicalPairing 2) σ ∧ OrderedAllP 2 σ)] :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * 2)) ↦
      IsConnectedPerm (canonicalPairing 2) σ ∧ OrderedAllP 2 σ)).card = 10 := by
  classical
  let P : Equiv.Perm (Fin 4) → Prop := fun σ ↦ (σ 0 = 0 ∨ σ 0 = 2) ∧ (σ 2 = 0 ∨ σ 2 = 2)
  let e1 : Equiv.Perm (Fin 4) := 1; let e2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let e3 : Equiv.Perm (Fin 4) := Equiv.swap 1 3; let e4 := e2 * e3
  have hdisc : Finset.univ.filter P = ({e1, e2, e3, e4} : Finset (Equiv.Perm (Fin 4))) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; constructor
    · rintro ⟨h0, h2⟩
      have h02 : (σ 0 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 2 ∧ σ 2 = 0) := by
        have := σ.injective.ne (a₁ := 0) (a₂ := 2) (by decide)
        rcases h0 with e | e <;> rcases h2 with f | f <;> simp_all
      have hinj : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → σ z = 1 ∨ σ z = 3 := fun z hz0 hz2 ↦ by
        have := σ.injective.ne hz0; have := σ.injective.ne hz2
        obtain ⟨y, hy⟩ : ∃ y : Fin 4, σ z = y := ⟨_, rfl⟩
        rcases h02 with ⟨e0, e2'⟩ | ⟨e0, e2'⟩ <;> fin_cases y <;> simp_all
      have h13 : (σ 1 = 1 ∧ σ 3 = 3) ∨ (σ 1 = 3 ∧ σ 3 = 1) := by
        have := σ.injective.ne (a₁ := 1) (a₂ := 3) (by decide)
        rcases hinj 1 (by decide) (by decide) with e1' | e1' <;>
          rcases hinj 3 (by decide) (by decide) with e3' | e3' <;> simp_all
      rcases h02 with ⟨e0, e2'⟩ | ⟨e0, e2'⟩ <;> rcases h13 with ⟨e1', e3'⟩ | ⟨e1', e3'⟩
      · left; apply perm4_eq_of_vals <;> [rw [e0]; rw [e1']; rw [e2']; rw [e3']] <;> decide
      · right; right; left
        apply perm4_eq_of_vals <;> [rw [e0]; rw [e1']; rw [e2']; rw [e3']] <;> decide
      · right; left
        apply perm4_eq_of_vals <;> [rw [e0]; rw [e1']; rw [e2']; rw [e3']] <;> decide
      · right; right; right
        apply perm4_eq_of_vals <;> [rw [e0]; rw [e1']; rw [e2']; rw [e3']] <;> decide
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, ?_⟩ <;> decide
  have hcardP : (Finset.univ.filter P).card = 4 := by
    rw [hdisc, Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  have hpart := Finset.card_filter_add_card_filter_not P
    (s := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
  have hcard_univ : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hconn_card : (Finset.univ.filter (IsConnectedPerm (canonicalPairing 2))).card = 20 := by
    have heq : Finset.univ.filter (IsConnectedPerm (canonicalPairing 2)) =
        {a ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))) | ¬ P a} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isConnectedPerm_two_iff σ
    have hsub := congrArg Finset.card heq; omega
  have hord := (@orderedAll_card_and_sum.{0} 2 _ instOrd).1
  rw [hconn_card] at hord; norm_num at hord; omega

private lemma cos2WalkCycles_two_len (σ : Equiv.Perm (Fin 4))
    (hconn : IsConnectedPerm (canonicalPairing 2) σ) :
    (cos2WalkCycles 2 σ).flatten.length = 4 := by
  obtain ⟨hcan, huniv, _⟩ := cos2WalkCycles_spec (n := 2) (by decide) hconn
  rw [← List.toFinset_card_of_nodup hcan.nodup_flatten,
    Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x),
    Finset.card_univ, Fintype.card_fin]

private lemma cos2WalkCycles_two_take1 {σ : Equiv.Perm (Fin 4)}
    (hconn : IsConnectedPerm (canonicalPairing 2) σ) :
    (cos2WalkCycles 2 σ).flatten.take 1 = [0] := by
  have hlen := cos2WalkCycles_two_len σ hconn
  have h0 : (cos2WalkCycles 2 σ).flatten[0]'(by omega) = 0 :=
    Fin.ext (congrArg Fin.val (cos2WalkCycles_flatten_next (n := 2) (by decide) hconn).1.2)
  rw [list_take_succ_eq_append _ (by omega), List.take_zero, List.nil_append, h0]

private lemma cos2WalkCycles_two_next {σ : Equiv.Perm (Fin 4)}
    (hconn : IsConnectedPerm (canonicalPairing 2) σ) {k : ℕ} (hk : k + 1 < 4)
    {pref : List (Fin 4)} (ht : (cos2WalkCycles 2 σ).flatten.take (k + 1) = pref) (w : Fin 4)
    (hw : (σ (pref[k]'(by rw [← ht, List.length_take, cos2WalkCycles_two_len σ hconn]; omega)) = w ∧
      w ∉ pref) ∨
      (σ (pref[k]'(by rw [← ht, List.length_take, cos2WalkCycles_two_len σ hconn]; omega)) ∈ pref ∧
        w = 2 ∧ (0 : Fin 4) ∈ pref ∧ (2 : Fin 4) ∉ pref)) :
    (cos2WalkCycles 2 σ).flatten.take (k + 2) = pref ++ [w] := by
  have hlen := cos2WalkCycles_two_len σ hconn
  have hlen_p : pref.length = k + 1 := by rw [← ht, List.length_take, hlen]; omega
  have hget : (cos2WalkCycles 2 σ).flatten[k]'(by omega) = pref[k]'(by omega) := by
    have hq := congrArg (·[k]?) ht
    simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte,
      List.getElem?_eq_getElem (show k < (cos2WalkCycles 2 σ).flatten.length by omega),
      List.getElem?_eq_getElem (show k < pref.length by omega)] at hq
    exact Option.some.inj hq
  have hs := (cos2WalkCycles_flatten_next (n := 2) (by decide) hconn).2 k (by omega)
  rw [ht, hget] at hs; rcases hw with ⟨heq, hnot⟩ | ⟨hmem, rfl, h0, h2⟩
  · rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd hnot h] at hs
    rw [list_take_succ_eq_append _ (by omega), ht, Option.some.inj hs]
  · have hnh : cos2NextHead? (canonicalPairing 2) pref.toFinset = some 2 :=
      (cos2NextHead?_eq_some_iff _ _ _).mpr ⟨by simpa using h2, by
        rw [canonicalPairing2_bar_vals.2.1]; simpa using h0,
        fun u _ _ ↦ by rw [canonicalPairing2_bar_vals.2.1]; exact Fin.zero_le u⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hmem h] at hs
    rw [list_take_succ_eq_append _ (by omega), ht, Option.some.inj (hs.trans hnh)]

private lemma orderedAll_n2_lists :
    (PrefixOrderedEnds 2 [0, 2, 1, 3] ∧ PrefixOrderedVerts 2 [0, 2, 1, 3]) ∧
    (PrefixOrderedEnds 2 [0, 1, 3, 2] ∧ PrefixOrderedVerts 2 [0, 1, 3, 2]) := by
  rw [prefixOrderedEnds_iff, prefixOrderedVerts_iff, prefixOrderedEnds_iff,
    prefixOrderedVerts_iff]
  refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩ <;>
    (simp only [List.length_cons, List.length_nil] at hj; interval_cases j <;> decide +revert)

/-- Explicit `n = 2` counterexample to the claim in `main.tex:128` that full vertex ordering
generates a single representative of each diagram topology:
`σ₁ = (0)(2 1 3)` and `σ₂ = (0 1 3)(2)` are distinct connected permutations both satisfying
`OrderedAllP 2`, yet `σ₂` is the conjugate of `σ₁` by `Hyperoctahedral.signFlip 0` (swapping
`0 ↔ 2`). -/
theorem orderedAll_n2_same_orbit_counterexample :
    let σ₁ : Equiv.Perm (Fin (2 * 2)) :=
      cycleListPerm [[⟨0, by decide⟩], [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]]
    let σ₂ : Equiv.Perm (Fin (2 * 2)) :=
      cycleListPerm [[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], [⟨2, by decide⟩]]
    IsConnectedPerm (canonicalPairing 2) σ₁ ∧ OrderedAllP 2 σ₁ ∧
    IsConnectedPerm (canonicalPairing 2) σ₂ ∧ OrderedAllP 2 σ₂ ∧
    σ₁ ≠ σ₂ ∧
    hyperoctahedralConj (Hyperoctahedral.signFlip (0 : Fin 2)) σ₁ = σ₂ := by
  intro σ₁ σ₂
  have hnd₁ : ([[0], [2, 1, 3]] : List (List (Fin 4))).flatten.Nodup := by decide
  have hnd₂ : ([[0, 1, 3], [2]] : List (List (Fin 4))).flatten.Nodup := by decide
  have hσ₁0 : σ₁ 0 = 0 := cycleListPerm_next _ hnd₁ (c := [0]) (by simp) 0 (by decide)
  have hσ₁2 : σ₁ 2 = 1 := cycleListPerm_next _ hnd₁ (c := [2, 1, 3]) (by simp) 0 (by decide)
  have hσ₁1 : σ₁ 1 = 3 := cycleListPerm_next _ hnd₁ (c := [2, 1, 3]) (by simp) 1 (by decide)
  have hσ₁3 : σ₁ 3 = 2 := cycleListPerm_next _ hnd₁ (c := [2, 1, 3]) (by simp) 2 (by decide)
  have hσ₂0 : σ₂ 0 = 1 := cycleListPerm_next _ hnd₂ (c := [0, 1, 3]) (by simp) 0 (by decide)
  have hσ₂1 : σ₂ 1 = 3 := cycleListPerm_next _ hnd₂ (c := [0, 1, 3]) (by simp) 1 (by decide)
  have hσ₂3 : σ₂ 3 = 0 := cycleListPerm_next _ hnd₂ (c := [0, 1, 3]) (by simp) 2 (by decide)
  have hσ₂2 : σ₂ 2 = 2 := cycleListPerm_next _ hnd₂ (c := [2]) (by simp) 0 (by decide)
  have hconn₁ : IsConnectedPerm (canonicalPairing 2) σ₁ :=
    (isConnectedPerm_two_iff σ₁).mpr fun ⟨_, h2⟩ ↦ by rw [hσ₁2] at h2; simp at h2
  have hconn₂ : IsConnectedPerm (canonicalPairing 2) σ₂ :=
    (isConnectedPerm_two_iff σ₂).mpr fun ⟨h0, _⟩ ↦ by rw [hσ₂0] at h0; simp at h0
  have hflat₁ : (cos2WalkCycles 2 σ₁).flatten = [0, 2, 1, 3] := by
    have ht := cos2WalkCycles_two_next hconn₁ (by decide) (cos2WalkCycles_two_take1 hconn₁) 2
      (Or.inr ⟨by simp [hσ₁0], rfl, by decide, by decide⟩)
    have ht := cos2WalkCycles_two_next hconn₁ (by decide) ht 1 (Or.inl ⟨by simp [hσ₁2], by decide⟩)
    have ht := cos2WalkCycles_two_next hconn₁ (by decide) ht 3 (Or.inl ⟨by simp [hσ₁1], by decide⟩)
    exact (List.take_of_length_le (le_of_eq (cos2WalkCycles_two_len σ₁ hconn₁))).symm.trans ht
  have hflat₂ : (cos2WalkCycles 2 σ₂).flatten = [0, 1, 3, 2] := by
    have ht := cos2WalkCycles_two_next hconn₂ (by decide) (cos2WalkCycles_two_take1 hconn₂) 1
      (Or.inl ⟨by simp [hσ₂0], by decide⟩)
    have ht := cos2WalkCycles_two_next hconn₂ (by decide) ht 3 (Or.inl ⟨by simp [hσ₂1], by decide⟩)
    have ht := cos2WalkCycles_two_next hconn₂ (by decide) ht 2
      (Or.inr ⟨by simp [hσ₂3], rfl, by decide, by decide⟩)
    exact (List.take_of_length_le (le_of_eq (cos2WalkCycles_two_len σ₂ hconn₂))).symm.trans ht
  have hord₁ : OrderedAllP 2 σ₁ := by rw [orderedAllP_iff, hflat₁]; exact orderedAll_n2_lists.1
  have hord₂ : OrderedAllP 2 σ₂ := by rw [orderedAllP_iff, hflat₂]; exact orderedAll_n2_lists.2
  have hne : σ₁ ≠ σ₂ := fun h ↦ by
    have := DFunLike.congr_fun h 0; rw [hσ₁0, hσ₂0] at this; exact absurd this (by decide)
  have hconj : hyperoctahedralConj (Hyperoctahedral.signFlip (0 : Fin 2)) σ₁ = σ₂ := by
    have hact (x) : hyperoctahedralConj (Hyperoctahedral.signFlip (0 : Fin 2)) σ₁
        (Equiv.swap (0 : Fin 4) 2 x) = Equiv.swap (0 : Fin 4) 2 (σ₁ x) := by
      have h := hyperoctahedralConj_apply (Hyperoctahedral.signFlip (0 : Fin 2)) σ₁ x
      rwa [hyperoctahedralVertAction_signFlip] at h
    refine perm4_eq_of_vals ?_ ?_ ?_ ?_ <;>
      [have h := hact 2; have h := hact 1; have h := hact 0; have h := hact 3] <;>
      simpa [Equiv.swap_apply_def, hσ₁0, hσ₁1, hσ₁2, hσ₁3, hσ₂0, hσ₂1, hσ₂2, hσ₂3] using h
  exact ⟨hconn₁, hord₁, hconn₂, hord₂, hne, hconj⟩

end

end Papers.arxiv_2309_13774
