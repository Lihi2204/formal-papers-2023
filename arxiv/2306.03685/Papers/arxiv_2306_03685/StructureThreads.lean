module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.StructureGaps
public import Papers.arxiv_2306_03685.KnownBounds

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Thread Permutations, Divisibility Theorem (`thm:gap`), and Bad Family (`cor:bad_parameters`)

Induced cyclic permutations `τ, δ` on warp threads and `ρ, λ` on weft threads (`lem:intersection`),
the divisibility theorem `gcd(n, s) * gcd(n, k) ∣ n` (`thm:gap`), and the infinite family of
parameters with `σ(n, k) = ⌊(n - 1) / k⌋ - 1` (`cor:bad_parameters`) from Section 2 of
`arXiv:2306.03685`.

## Main declarations

- `Papers.arxiv_2306_03685.tau`, `Papers.arxiv_2306_03685.delta`,
  `Papers.arxiv_2306_03685.rho`, `Papers.arxiv_2306_03685.lambda`,
  `Papers.arxiv_2306_03685.lemma_intersection`: `tau` is a single `d_s`-cycle on warp threads and
  `rho` is a single `d_k`-cycle on weft threads.
- `Papers.arxiv_2306_03685.thm_gap_of_params`, `Papers.arxiv_2306_03685.thm_gap`: if an
  `(s, k)`-clash-free permutation exists in the gap regime (`1 ≤ r < s, k`), then
  `Nat.gcd n s * Nat.gcd n k ∣ n`.
- `Papers.arxiv_2306_03685.sigma_eq_div_sub_one_of_bad_family`,
  `Papers.arxiv_2306_03685.corollary_bad_parameters`: infinitely many `(n, k)` satisfy
  `sigma n k = (n - 1) / k - 1`.

## Source correspondence

- `main.tex` (`sec:structure`, lines 317–342): Lemma
  `lem:intersection`, Theorem `thm:gap`, and Corollary `cor:bad_parameters`.
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### Section 2.6: Thread Permutations `τ, δ, ρ, λ` and `lem:intersection` -/

private noncomputable def descendPerm {n q : ℕ} (p : ZMod n → ZMod q) (hp : Function.Surjective p)
    (f : Equiv.Perm (ZMod n)) (hf : ∀ x y : ZMod n, p x = p y → p (f x) = p (f y))
    (hfinv : ∀ x y : ZMod n, p x = p y → p (f.symm x) = p (f.symm y)) :
    Equiv.Perm (ZMod q) where
  toFun z := p (f (Function.surjInv hp z))
  invFun z := p (f.symm (Function.surjInv hp z))
  left_inv z := by
    dsimp; rw [hfinv _ _ (Function.surjInv_eq hp _), f.symm_apply_apply, Function.surjInv_eq hp z]
  right_inv z := by
    dsimp; rw [hf _ _ (Function.surjInv_eq hp _), f.apply_symm_apply, Function.surjInv_eq hp z]

/-- Permutation `τ` of warp threads `ZMod (Nat.gcd n s)` induced by `topPerm`. -/
noncomputable def tau (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    Equiv.Perm (ZMod (Nat.gcd n s)) := by
  classical
  exact if hf : (∀ x y : ZMod n, warpProj n s x = warpProj n s y →
      warpProj n s (topPerm n s k π x) = warpProj n s (topPerm n s k π y)) ∧
      (∀ x y : ZMod n, warpProj n s x = warpProj n s y →
      warpProj n s (bottomPerm n s k π x) = warpProj n s (bottomPerm n s k π y)) then
    descendPerm (warpProj n s) (warpProj_surjective n s) (topPerm n s k π) hf.1 hf.2
  else
    Equiv.refl _

/-- Inverse `δ = τ⁻¹` of `tau`, induced by `bottomPerm`. -/
noncomputable def delta (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    Equiv.Perm (ZMod (Nat.gcd n s)) :=
  (tau n s k π).symm

/-- Permutation `ρ` of weft threads `ZMod (Nat.gcd n k)` induced by `rightPerm`. -/
noncomputable def rho (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    Equiv.Perm (ZMod (Nat.gcd n k)) := by
  classical
  exact if hf : (∀ x y : ZMod n, weftProj n k (π x) = weftProj n k (π y) →
      weftProj n k (π (rightPerm n s x)) = weftProj n k (π (rightPerm n s y))) ∧
      (∀ x y : ZMod n, weftProj n k (π x) = weftProj n k (π y) →
      weftProj n k (π (leftPerm n s x)) = weftProj n k (π (leftPerm n s y))) then
    descendPerm (fun x ↦ weftProj n k (π x))
      ((weftProj_surjective n k).comp π.surjective) (rightPerm n s) hf.1 hf.2
  else
    Equiv.refl _

/-- Inverse `λ = ρ⁻¹` of `rho`, induced by `leftPerm`. -/
noncomputable def lambda (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    Equiv.Perm (ZMod (Nat.gcd n k)) :=
  (rho n s k π).symm

@[simp, grind =] theorem tau_delta (n s k : ℕ) (π : Equiv.Perm (ZMod n))
    (x : ZMod (Nat.gcd n s)) : tau n s k π (delta n s k π x) = x :=
  (tau n s k π).apply_symm_apply x

@[simp, grind =] theorem delta_tau (n s k : ℕ) (π : Equiv.Perm (ZMod n))
    (x : ZMod (Nat.gcd n s)) : delta n s k π (tau n s k π x) = x :=
  (tau n s k π).symm_apply_apply x

@[simp, grind =] theorem rho_lambda (n s k : ℕ) (π : Equiv.Perm (ZMod n))
    (y : ZMod (Nat.gcd n k)) : rho n s k π (lambda n s k π y) = y :=
  (rho n s k π).apply_symm_apply y

@[simp, grind =] theorem lambda_rho (n s k : ℕ) (π : Equiv.Perm (ZMod n))
    (y : ZMod (Nat.gcd n k)) : lambda n s k π (rho n s k π y) = y :=
  (rho n s k π).symm_apply_apply y

theorem tau_warpProj {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    tau n s k π (warpProj n s i) = warpProj n s (topPerm n s k π i) := by
  have hcomm_of : ∀ f : Equiv.Perm (ZMod n),
      (∀ z, f (rightPerm n s z) = rightPerm n s (f z)) →
      ∀ x y : ZMod n, warpProj n s x = warpProj n s y →
      warpProj n s (f x) = warpProj n s (f y) := fun f hcomm x y hxy ↦ by
    have h1 : ∀ a b : ZMod n, warpProj n s a = warpProj n s b ↔
        ∃ m : ℕ, b = a + ((m * s : ℕ) : ZMod n) :=
      zmod_castHom_eq_iff_exists_mul (by omega)
    obtain ⟨m, rfl⟩ := (h1 x y).mp hxy
    have hpow : ∀ t : ℕ, f (x + ((t * s : ℕ) : ZMod n)) = f x + ((t * s : ℕ) : ZMod n) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : x + (((t + 1) * s : ℕ) : ZMod n) =
            rightPerm n s (x + ((t * s : ℕ) : ZMod n)) := by
          rw [Nat.succ_mul, Nat.cast_add, rightPerm_apply, add_assoc]
        rw [hstep, hcomm, ih, rightPerm_apply, Nat.succ_mul, Nat.cast_add, add_assoc]
    exact (h1 _ _).mpr ⟨m, hpow m⟩
  have hf : (∀ x y : ZMod n, warpProj n s x = warpProj n s y →
      warpProj n s (topPerm n s k π x) = warpProj n s (topPerm n s k π y)) ∧
      (∀ x y : ZMod n, warpProj n s x = warpProj n s y →
      warpProj n s (bottomPerm n s k π x) = warpProj n s (bottomPerm n s k π y)) :=
    ⟨hcomm_of _ (topPerm_rightPerm_comm hn hr1 hrs hrk hπ),
     hcomm_of _ (bottomPerm_rightPerm_comm hn hr1 hrs hrk hπ)⟩
  have htau : tau n s k π =
      descendPerm (warpProj n s) (warpProj_surjective n s) (topPerm n s k π) hf.1 hf.2 := by
    dsimp only [tau]
    split_ifs
    rfl
  rw [htau]
  exact hf.1 _ _ (Function.surjInv_eq (warpProj_surjective n s) (warpProj n s i))

theorem delta_warpProj {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    delta n s k π (warpProj n s i) = warpProj n s (bottomPerm n s k π i) := by
  apply (tau n s k π).injective
  rw [tau_delta, tau_warpProj hn hr1 hrs hrk hπ, topPerm_bottomPerm]

theorem tau_pow_warpProj {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (m : ℕ) (i : ZMod n) :
    (tau n s k π ^ m) (warpProj n s i) = warpProj n s ((topPerm n s k π ^ m) i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      tau_warpProj hn hr1 hrs hrk hπ]

theorem rho_weftProj {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    rho n s k π (weftProj n k (π i)) = weftProj n k (π (rightPerm n s i)) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  have hcomm_of : ∀ g : Equiv.Perm (ZMod n),
      (∀ z, topPerm n s k π (g z) = g (topPerm n s k π z)) →
      ∀ x y : ZMod n, weftProj n k (π x) = weftProj n k (π y) →
      weftProj n k (π (g x)) = weftProj n k (π (g y)) := fun g hcomm x y hxy ↦ by
    obtain ⟨m, rfl⟩ := (reachable_of_adj_perm (weftGraph n s k π) (topPerm n s k π)
      (weftGraph_adj_iff hn hr1 hrs hrk hπ) x y).mp
      ((weftGraph_reachable_iff hn hr1 hrs hrk hπ x y).mpr hxy)
    have hpow : ∀ t : ℕ, g ((topPerm n s k π ^ t) x) = (topPerm n s k π ^ t) (g x) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hcomm, ih]
    exact (weftGraph_reachable_iff hn hr1 hrs hrk hπ _ _).mp
      ((reachable_of_adj_perm (weftGraph n s k π) (topPerm n s k π)
        (weftGraph_adj_iff hn hr1 hrs hrk hπ) _ _).mpr ⟨m, (hpow m).symm⟩)
  have hf : (∀ x y : ZMod n, weftProj n k (π x) = weftProj n k (π y) →
      weftProj n k (π (rightPerm n s x)) = weftProj n k (π (rightPerm n s y))) ∧
      (∀ x y : ZMod n, weftProj n k (π x) = weftProj n k (π y) →
      weftProj n k (π (leftPerm n s x)) = weftProj n k (π (leftPerm n s y))) :=
    ⟨hcomm_of _ (topPerm_rightPerm_comm hn hr1 hrs hrk hπ),
     hcomm_of _ (topPerm_leftPerm_comm hn hr1 hrs hrk hπ)⟩
  have hrho : rho n s k π = descendPerm (fun x ↦ weftProj n k (π x))
      ((weftProj_surjective n k).comp π.surjective) (rightPerm n s) hf.1 hf.2 := by
    dsimp only [rho]
    split_ifs
    rfl
  rw [hrho]
  exact hf.1 _ _ (Function.surjInv_eq ((weftProj_surjective n k).comp π.surjective) _)

theorem lambda_weftProj {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    lambda n s k π (weftProj n k (π i)) = weftProj n k (π (leftPerm n s i)) := by
  apply (rho n s k π).injective
  rw [rho_lambda, rho_weftProj hn hr1 hrs hrk hπ, rightPerm_leftPerm]

theorem rho_pow_weftProj {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (m : ℕ) (i : ZMod n) :
    (rho n s k π ^ m) (weftProj n k (π i)) = weftProj n k (π ((rightPerm n s ^ m) i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      rho_weftProj hn hr1 hrs hrk hπ]

private theorem transitive_perm_order_and_bijective {α : Type*} [Fintype α]
    [Nonempty α] (σ : Equiv.Perm α) (htrans : ∀ x y : α, ∃ m : ℕ, (σ ^ m) x = y) :
    orderOf σ = Fintype.card α ∧
      ∀ x : α, Function.Bijective (fun m : Fin (Fintype.card α) ↦ (σ ^ m.val) x) := by
  classical
  have hunif : ∀ (d : ℕ) (x : α), (σ ^ d) x = x → σ ^ d = 1 := fun d x hx ↦ by
    ext y; obtain ⟨m, rfl⟩ := htrans x y
    rw [← Equiv.Perm.mul_apply, Commute.pow_pow_self σ d m, Equiv.Perm.mul_apply, hx,
      Equiv.Perm.one_apply]
  have hord_le : orderOf σ ≤ Fintype.card α := by
    obtain ⟨x₀⟩ := ‹Nonempty α›
    have hfin : (Finset.univ.image fun m : Fin (Fintype.card α + 1) ↦ (σ ^ m.val) x₀).card ≤
        Fintype.card α := Finset.card_le_univ _
    have hlt : (Finset.univ.image fun m : Fin (Fintype.card α + 1) ↦ (σ ^ m.val) x₀).card <
        (Finset.univ : Finset (Fin (Fintype.card α + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, _, b, _, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (fun a _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have hstep : ∀ a b : Fin (Fintype.card α + 1),
        a ≠ b → (σ ^ a.val) x₀ = (σ ^ b.val) x₀ → a.val ≤ b.val → orderOf σ ≤ Fintype.card α := by
      intro a b hab heq hle
      have hlt_val : a.val < b.val := lt_of_le_of_ne hle (Fin.val_ne_of_ne hab)
      have hdiff : (σ ^ (b.val - a.val)) x₀ = x₀ := by
        apply (σ ^ a.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt_val.le, heq]
      have hdvd := orderOf_dvd_of_pow_eq_one (hunif (b.val - a.val) x₀ hdiff)
      have hle_diff := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases le_total a.val b.val with hle | hle
    · exact hstep a b hab heq hle
    · exact hstep b a hab.symm heq.symm hle
  have hcard_le : Fintype.card α ≤ orderOf σ := by
    obtain ⟨x₀⟩ := ‹Nonempty α›
    have hsurj : Function.Surjective (fun m : Fin (orderOf σ) ↦ (σ ^ m.val) x₀) := fun y ↦ by
      obtain ⟨m, rfl⟩ := htrans x₀ y
      exact ⟨⟨m % orderOf σ, Nat.mod_lt _ (orderOf_pos σ)⟩,
        (perm_pow_apply_eq_iff σ hunif x₀ _ _).mpr (Nat.mod_mod _ _)⟩
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
  have hord : orderOf σ = Fintype.card α := le_antisymm hord_le hcard_le
  refine ⟨hord, fun x ↦ ?_⟩
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
  refine ⟨fun m₁ m₂ heq ↦ Fin.ext ?_, rfl⟩
  rw [perm_pow_apply_eq_iff σ hunif x, hord, Nat.mod_eq_of_lt m₁.isLt,
    Nat.mod_eq_of_lt m₂.isLt] at heq
  exact heq

private theorem tau_transitive {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π)
    (x y : ZMod (Nat.gcd n s)) : ∃ m : ℕ, (tau n s k π ^ m) x = y := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero (Nat.gcd n s) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left s (by omega))⟩
  obtain ⟨i₀, rfl⟩ := warpProj_surjective n s x
  obtain ⟨j₀, rfl⟩ := warpProj_surjective n s y
  have hs0 : warpProj n s (s : ZMod n) = 0 := by
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right n s
    have hs_cast : (s : ZMod n) = (Nat.gcd n s : ZMod n) * (t : ZMod n) := by
      rw [← Nat.cast_mul, ← ht]
    change ZMod.castHom (Nat.gcd_dvd_left n s) (ZMod (Nat.gcd n s)) (s : ZMod n) = 0
    rw [hs_cast, map_mul]
    simp only [map_natCast, ZMod.natCast_self, zero_mul]
  let S : Set (ZMod n) := {j | ∃ m : ℕ, (tau n s k π ^ m) (warpProj n s i₀) = warpProj n s j}
  have hS : S = Set.univ := torus_closure hn hr1 hrs hrk hπ S ⟨i₀, 0, rfl⟩
    (fun j ⟨m, hm⟩ ↦ ⟨m, by simpa [rightPerm_apply, map_add, hs0] using hm⟩)
    (fun j ⟨m, hm⟩ ↦ ⟨m + 1, by
      rw [pow_succ', Equiv.Perm.mul_apply, hm, tau_warpProj hn hr1 hrs hrk hπ]⟩)
    (fun j ⟨m, hm⟩ ↦ ⟨m + (orderOf (tau n s k π) - 1), by
      obtain ⟨t, ht⟩ : ∃ t : ℕ, t + 1 = orderOf (tau n s k π) :=
        ⟨orderOf (tau n s k π) - 1, Nat.sub_add_cancel (orderOf_pos (tau n s k π))⟩
      calc (tau n s k π ^ (m + (orderOf (tau n s k π) - 1))) (warpProj n s i₀)
          = (tau n s k π ^ (m + t)) (warpProj n s i₀) := by rw [← Nat.add_sub_cancel t 1, ht]
        _ = delta n s k π ((tau n s k π ^ (m + t + 1)) (warpProj n s i₀)) := by
              rw [pow_succ', Equiv.Perm.mul_apply, delta_tau]
        _ = delta n s k π ((tau n s k π ^ (m + orderOf (tau n s k π))) (warpProj n s i₀)) := by
              rw [add_assoc, ht]
        _ = delta n s k π ((tau n s k π ^ m) (warpProj n s i₀)) := by
              rw [pow_add, Equiv.Perm.mul_apply, pow_orderOf_eq_one, Equiv.Perm.one_apply]
        _ = warpProj n s (bottomPerm n s k π j) := by
              rw [hm, delta_warpProj hn hr1 hrs hrk hπ]⟩)
  have hj0 : j₀ ∈ S := by rw [hS]; exact Set.mem_univ j₀
  exact hj0

private theorem rho_transitive {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π)
    (x y : ZMod (Nat.gcd n k)) : ∃ m : ℕ, (rho n s k π ^ m) x = y := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero (Nat.gcd n k) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left k (by omega))⟩
  obtain ⟨i₀, rfl⟩ := ((weftProj_surjective n k).comp π.surjective) x
  obtain ⟨j₀, rfl⟩ := ((weftProj_surjective n k).comp π.surjective) y
  have hk0 : weftProj n k (k : ZMod n) = 0 := by
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right n k
    have hk_cast : (k : ZMod n) = (Nat.gcd n k : ZMod n) * (t : ZMod n) := by
      rw [← Nat.cast_mul, ← ht]
    change ZMod.castHom (Nat.gcd_dvd_left n k) (ZMod (Nat.gcd n k)) (k : ZMod n) = 0
    rw [hk_cast, map_mul]
    simp only [map_natCast, ZMod.natCast_self, zero_mul]
  let S : Set (ZMod n) :=
    {j | ∃ m : ℕ, (rho n s k π ^ m) (weftProj n k (π i₀)) = weftProj n k (π j)}
  have hS : S = Set.univ := torus_closure hn hr1 hrs hrk hπ S ⟨i₀, 0, rfl⟩
    (fun j ⟨m, hm⟩ ↦ ⟨m + 1, by
      rw [pow_succ', Equiv.Perm.mul_apply, hm, rho_weftProj hn hr1 hrs hrk hπ]⟩)
    (fun j ⟨m, hm⟩ ↦ ⟨m, by simpa [pi_topPerm, map_add, hk0] using hm⟩)
    (fun j ⟨m, hm⟩ ↦ ⟨m, by simpa [pi_bottomPerm, map_sub, hk0] using hm⟩)
  have hj0 : j₀ ∈ S := by rw [hS]; exact Set.mem_univ j₀
  exact hj0

theorem orderOf_tau {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) :
    orderOf (tau n s k π) = Nat.gcd n s := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero (Nat.gcd n s) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left s (by omega))⟩
  simpa [ZMod.card] using
    (transitive_perm_order_and_bijective (tau n s k π) (tau_transitive hn hr1 hrs hrk hπ)).1

theorem tau_orbit_bijective {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (x : ZMod (Nat.gcd n s)) :
    Function.Bijective (fun m : Fin (Nat.gcd n s) ↦ (tau n s k π ^ m.val) x) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero (Nat.gcd n s) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left s (by omega))⟩
  simpa [ZMod.card] using
    (transitive_perm_order_and_bijective (tau n s k π) (tau_transitive hn hr1 hrs hrk hπ)).2 x

theorem orderOf_rho {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) :
    orderOf (rho n s k π) = Nat.gcd n k := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero (Nat.gcd n k) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left k (by omega))⟩
  simpa [ZMod.card] using
    (transitive_perm_order_and_bijective (rho n s k π) (rho_transitive hn hr1 hrs hrk hπ)).1

theorem rho_orbit_bijective {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (y : ZMod (Nat.gcd n k)) :
    Function.Bijective (fun m : Fin (Nat.gcd n k) ↦ (rho n s k π ^ m.val) y) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero (Nat.gcd n k) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left k (by omega))⟩
  simpa [ZMod.card] using
    (transitive_perm_order_and_bijective (rho n s k π) (rho_transitive hn hr1 hrs hrk hπ)).2 y

/-- Lemma `lem:intersection`: `tau` is a single `d_s`-cycle on warp threads and `rho` is a single
`d_k`-cycle on weft threads. -/
theorem lemma_intersection {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n ((n - 1) / k) k π) :
    let s := (n - 1) / k
    (∀ x : ZMod (Nat.gcd n s),
      Function.Bijective (fun m : Fin (Nat.gcd n s) ↦ (tau n s k π ^ m.val) x)) ∧
    orderOf (tau n s k π) = Nat.gcd n s ∧
    (∀ y : ZMod (Nat.gcd n k),
      Function.Bijective (fun m : Fin (Nat.gcd n k) ↦ (rho n s k π ^ m.val) y)) ∧
    orderOf (rho n s k π) = Nat.gcd n k := by
  intro s
  obtain ⟨hn, hr1⟩ := standing_of_div hk hkn
  exact ⟨tau_orbit_bijective hn hr1 hrs hrk hπ, orderOf_tau hn hr1 hrs hrk hπ,
    rho_orbit_bijective hn hr1 hrs hrk hπ, orderOf_rho hn hr1 hrs hrk hπ⟩

/-! ### Section 2.7: Divisibility Theorem `thm:gap` and `cor:bad_parameters` -/

theorem thm_gap_of_params {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hex : ∃ π : Equiv.Perm (ZMod n), IsClashFree n s k π) :
    Nat.gcd n s * Nat.gcd n k ∣ n := by
  obtain ⟨π, hπ⟩ := hex
  let M := n / Nat.gcd n k
  have htop_pow : topPerm n s k π ^ M = 1 := by
    change topPerm n s k π ^ (n / Nat.gcd n k) = 1
    rw [← orderOf_topPerm hn hr1 hrs hrk π, pow_orderOf_eq_one]
  have htau_pow : tau n s k π ^ M = 1 := by
    ext x; obtain ⟨i, rfl⟩ := warpProj_surjective n s x
    rw [tau_pow_warpProj hn hr1 hrs hrk hπ, htop_pow, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  have hdvd : Nat.gcd n s ∣ M := by
    rw [← orderOf_tau hn hr1 hrs hrk hπ]
    exact orderOf_dvd_of_pow_eq_one htau_pow
  obtain ⟨q, hq⟩ := hdvd
  have hn_eq : M * Nat.gcd n k = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
  exact ⟨q, by calc n = M * Nat.gcd n k := hn_eq.symm
    _ = Nat.gcd n s * Nat.gcd n k * q := by rw [hq]; ring⟩

/-- Theorem `thm:gap`: if an `(s, k)`-clash-free permutation of `ZMod n` exists with
`s = (n - 1) / k`, `r = n - s * k`, `r < k`, and `r < s`, then `Nat.gcd n s * Nat.gcd n k ∣ n`. -/
theorem thm_gap {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    (hex : ∃ π : Equiv.Perm (ZMod n), IsClashFree n ((n - 1) / k) k π) :
    Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n := by
  obtain ⟨hn, hr1⟩ := standing_of_div hk hkn
  exact thm_gap_of_params hn hr1 hrs hrk hex

/-- Explicit bad parameter family (`cor:bad_parameters`): when `10 ≤ k`, `k % 4 = 2`,
`6 ≤ s < k`, `s % 4 = 2`, and `n = s * k + s - 4`, we have `sigma n k = (n - 1) / k - 1`. -/
theorem sigma_eq_div_sub_one_of_bad_family {n s k : ℕ}
    (hk10 : 10 ≤ k) (hk4 : k % 4 = 2) (hs6 : 6 ≤ s) (hsk : s < k) (hs4 : s % 4 = 2)
    (hn : n = s * k + s - 4) :
    sigma n k = (n - 1) / k - 1 := by
  have hk2 : 2 ≤ k := by omega
  have hsk_ge : 60 ≤ s * k := by nlinarith
  have hn_add : n + 4 = s * k + s := by omega
  have hkn : k < n := by nlinarith
  have hdiv : (n - 1) / k = s := by
    refine le_antisymm ?_ ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
    rw [Nat.succ_mul]
    omega
  have hrk : n - (n - 1) / k * k < k := by rw [hdiv]; omega
  have hrs : n - (n - 1) / k * k < (n - 1) / k := by rw [hdiv]; omega
  have hs_div2 : 2 ∣ s := ⟨s / 2, by omega⟩
  have hk_div2 : 2 ∣ k := ⟨k / 2, by omega⟩
  obtain ⟨m, hm⟩ := dvd_mul_of_dvd_left hs_div2 k
  have hn_div2 : 2 ∣ n := ⟨m + s / 2 - 2, by omega⟩
  have hdvd4 : 4 ∣ Nat.gcd n s * Nat.gcd n k := by
    obtain ⟨a, ha⟩ := Nat.dvd_gcd hn_div2 hs_div2
    obtain ⟨b, hb⟩ := Nat.dvd_gcd hn_div2 hk_div2
    exact ⟨a * b, by rw [ha, hb]; ring⟩
  have hndvd4 : ¬ 4 ∣ n := by
    set qs := s / 4; set qk := k / 4
    have hs_eq : s = 4 * qs + 2 := by omega
    have hk_eq : k = 4 * qk + 2 := by omega
    have hsk_eq : s * k = 4 * (4 * qs * qk + 2 * qs + 2 * qk) + 4 := by
      rw [hs_eq, hk_eq]; ring
    have hn_eq : n = 4 * (4 * qs * qk + 2 * qs + 2 * qk + qs) + 2 := by omega
    omega
  have hndvd : ¬ Nat.gcd n s * Nat.gcd n k ∣ n := fun h ↦ hndvd4 (dvd_trans hdvd4 h)
  rcases sigma_mem_pair hk2 hkn with hpred | heq
  · exact hpred
  · exfalso
    obtain ⟨π, hπ⟩ := exists_isClashFree_sigma hk2 hkn
    rw [heq] at hπ
    have hg := thm_gap (by omega) hkn hrk hrs ⟨π, hπ⟩
    rw [hdiv] at hg
    exact hndvd hg

/-- Corollary `cor:bad_parameters`: there are infinitely many pairs `(n, k)` with `2 ≤ k < n`
such that `sigma n k = (n - 1) / k - 1`. -/
theorem corollary_bad_parameters :
    {p : ℕ × ℕ | 2 ≤ p.2 ∧ p.2 < p.1 ∧ sigma p.1 p.2 = (p.1 - 1) / p.2 - 1}.Infinite := by
  let f : ℕ → ℕ × ℕ := fun m ↦ (6 * (4 * m + 10) + 2, 4 * m + 10)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m₁ m₂ h
    have h2 : 4 * m₁ + 10 = 4 * m₂ + 10 := congrArg Prod.snd h
    omega
  · intro m
    dsimp only [Set.mem_ofPred_eq, f]
    refine ⟨by omega, by omega, ?_⟩
    exact sigma_eq_div_sub_one_of_bad_family (s := 6) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

end Papers.arxiv_2306_03685
