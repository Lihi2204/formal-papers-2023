module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei,
"A more general framework than the delta-primary hyperideals",
arXiv:2304.13526 (v1), https://arxiv.org/abs/2304.13526.
Original paper copyright (c) 2023 M. Anbarloei, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author(s) is implied.
See README.md. -/

public import Papers.arxiv_2304_13526.StronglyAndZero

import Mathlib.Tactic.FinCases

/-!
# $\delta\delta'$-Homomorphisms, Quotients, Subhyperrings, and Cartesian Products

This module formalizes the morphism, quotient, subhyperring, and Cartesian-product theorems in
Section 2 of M. Anbarloei, "A more general framework than the $\delta$-primary hyperideals"
(`arXiv:2304.13526v1`):

1. **Preimage and epimorphic image under $\delta\delta'$-homomorphisms (`main.tex:413-431`)**:
   `theorem_2_34_i`, `theorem_2_34_ii`, `theorem_2_34_iii`, `theorem_2_34_iii_weakly`, and the
   bundled summary `theorem_2_34`.
2. **Quotient and subhyperring descent (`main.tex:445-456`)**:
   `theorem_2_35` (`main.tex:445-447`) and `theorem_2_36_repaired` (`main.tex:451-453`, together
   with the unconditional specialization `theorem_2_36_delta0` for `delta0`).
3. **Binary and finite Cartesian products (`main.tex:195-207`, `main.tex:457-475`)**:
   - `theorem_2_8_repaired` (`main.tex:195-198`, sharp at $n = 2$ for all $m \ge 2, t \ge 1$) and
     `theorem_2_9_repaired` (`main.tex:202-204`, sharp for $(2, 2)$-absorbing product hyperideals on
     arbitrary nonempty finite direct products `∀ i : ι, G i`, with explicit specialization
     `theorem_2_9_repaired_two_factors`).
   - `theorem_2_37` (`main.tex:457-460`): weakly $(t, n)$-absorbing $\delta$-semiprimary
     $Q_1 \times G_2$ upgrades to $(t, n)$-absorbing $\delta$-semiprimary when $G_2$ is nontrivial.
   - `theorem_2_38_repaired` (`main.tex:465-467`): weakly $(t, n)$-absorbing $\delta$-semiprimary
     `piHyperideal Q ≠ ⊥` on `Fin (t * (n - 1) + 1)` upgrades to $(t, n)$-absorbing
     $\delta$-semiprimary when each $\delta_i$ satisfies `HasPropertyP` and each factor is
     nontrivial.
   - `theorem_2_39_repaired` and `theorem_2_39_repaired_two_factors` (`main.tex:471-473`): sharp
     product decompositions of weakly $(2, 2)$-absorbing $\delta$-semiprimary product hyperideals
     under `HasPropertyP`.

## Main declarations

- `Papers.arxiv_2304_13526.theorem_2_34`, `Papers.arxiv_2304_13526.theorem_2_35`,
  `Papers.arxiv_2304_13526.theorem_2_36_repaired`
- `Papers.arxiv_2304_13526.theorem_2_8_repaired`,
  `Papers.arxiv_2304_13526.theorem_2_9_repaired`
- `Papers.arxiv_2304_13526.theorem_2_37`,
  `Papers.arxiv_2304_13526.theorem_2_38_repaired`,
  `Papers.arxiv_2304_13526.theorem_2_39_repaired`,
  `Papers.arxiv_2304_13526.theorem_2_39_repaired_two_factors`

## Formalization Notes

- At `main.tex:195-198`, Case 3 constructs $(tn - t + 1) + 1 = tn - t + 2$ elements on $G_1 \times
  G_2$, which equals $(t + 1)(n - 1) + 1$ only when $n = 2$; for $n \ge 3$ it fails
  (`Counterexamples.counterexample_theorem_2_8`).
- At `main.tex:202-204`, $(3, 2)$-absorbing product hyperideals on $(\mathbb{Z}/2\mathbb{Z})^3$ can
  have $\delta_i(Q_i) \neq \top$ in all three coordinates
  (`Counterexamples.counterexample_theorem_2_9`); the sharp statement holds at $(2, 2)$ across
  arbitrary nonempty finite products (`theorem_2_9_repaired`).
- At `main.tex:451-453`, restricting to a subhyperring requires compatibility of the subhyperring's
  expansion with $\delta$ (`Counterexamples.counterexample_theorem_2_36`).
- At `main.tex:465-467`, `Q = ⊥` in $(\mathbb{Z}/2\mathbb{Z})^3$ refutes upgrade without `Q ≠ ⊥`
  (`Counterexamples.counterexample_theorem_2_38`).
- At `main.tex:471-473`, the proof invokes the $(tn - t + 1)$-factor upgrade on a $(t + 1, n)$-
  absorbing hyperideal (which requires $(t + 1)(n - 1) + 1$ factors) and fails even for `Q ≠ ⊥` on
  two factors (`Counterexamples.counterexample_theorem_2_39`).
-/

@[expose] public section

namespace Papers.arxiv_2304_13526

open Hyperstructure
open Hyperstructure.CanonicalMAryHypergroup
open Hyperstructure.CommKrasnerMNHyperring
open scoped Subhyperring

/-! ### Section 1: $\delta\delta'$-Homomorphisms, Quotients, and Subhyperrings -/

section HomQuotientSub
variable {m n : ℕ} {G₁ G₂ : Type*}
  [CommKrasnerMNHyperring m n G₁] [CommKrasnerMNHyperring m n G₂]

/-- Every good unital homomorphism commutes with `gIter`. -/
theorem map_gIter_hom (f : KrasnerMNHom m n G₁ G₂) (k : ℕ)
    (a : Fin (k * (n - 1) + 1) → G₁) :
    f (gIter (m := m) (n := n) k a) = gIter (m := m) (n := n) k (f ∘ a) := by
  induction k with
  | zero => simp [gIter_zero]
  | succ k ih =>
    rw [gIter_succ, gIter_succ, f.map_hmul]
    congr 1
    funext j
    simp only [Function.comp_apply]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      exact ih _
    · simp [hj]

/-- Preimage of a proper hyperideal along a good unital homomorphism is proper. -/
theorem comap_ne_top_of_ne_top (f : KrasnerMNHom m n G₁ G₂) {Q₂ : Hyperideal m n G₂}
    (hQ₂ : Q₂ ≠ ⊤) : f.comap Q₂ ≠ ⊤ := by
  rw [Hyperideal.ne_top_iff_one_not_mem, KrasnerMNHom.mem_comap, f.map_one]
  exact Hyperideal.ne_top_iff_one_not_mem.mp hQ₂

/-- Preimage of a $(t, n)$-absorbing $\delta'$-semiprimary hyperideal along a
$\delta\delta'$-homomorphism is $(t, n)$-absorbing $\delta$-semiprimary. -/
theorem theorem_2_34_i {δ : HyperidealExpansion m n G₁} {δ' : HyperidealExpansion m n G₂}
    {f : KrasnerMNHom m n G₁ G₂} (hf : IsDeltaHom δ δ' f) {t : ℕ} {Q₂ : Hyperideal m n G₂}
    (hQ₂ : IsTNAbsorbingDeltaSemiprimary δ' t Q₂) :
    IsTNAbsorbingDeltaSemiprimary δ t (f.comap Q₂) := by
  rcases hQ₂ with ⟨ht, hn, hne₂, habs₂⟩
  refine ⟨ht, hn, comap_ne_top_of_ne_top f hne₂, fun a ha ↦ ?_⟩
  rw [KrasnerMNHom.mem_comap, map_gIter_hom] at ha
  rcases habs₂ (f ∘ a) ha with ⟨e, he⟩
  refine ⟨e, ?_⟩
  rw [hf Q₂, KrasnerMNHom.mem_comap, map_gIter_hom]
  exact he

/-- Preimage of a weakly $(t, n)$-absorbing $\delta'$-semiprimary hyperideal along a
$\delta\delta'$-homomorphism whose kernel is weakly $(t, n)$-absorbing $\delta$-semiprimary is
weakly $(t, n)$-absorbing $\delta$-semiprimary. -/
theorem theorem_2_34_ii {δ : HyperidealExpansion m n G₁} {δ' : HyperidealExpansion m n G₂}
    {f : KrasnerMNHom m n G₁ G₂} (hf : IsDeltaHom δ δ' f) {t : ℕ} {Q₂ : Hyperideal m n G₂}
    (hQ₂ : IsWeaklyTNAbsorbingDeltaSemiprimary δ' t Q₂)
    (hker : IsWeaklyTNAbsorbingDeltaSemiprimary δ t f.ker) :
    IsWeaklyTNAbsorbingDeltaSemiprimary δ t (f.comap Q₂) := by
  rcases hQ₂ with ⟨ht, hn, hne₂, habs₂⟩
  refine ⟨ht, hn, comap_ne_top_of_ne_top f hne₂, fun a ha0 ha ↦ ?_⟩
  rw [KrasnerMNHom.mem_comap, map_gIter_hom] at ha
  by_cases hfa0 : gIter (m := m) (n := n) t (f ∘ a) = 0
  · have hmem_ker : gIter (m := m) (n := n) t a ∈ f.ker := by
      rw [KrasnerMNHom.mem_ker, map_gIter_hom]; exact hfa0
    rcases hker.2.2.2 a ha0 hmem_ker with ⟨e, he⟩
    have hker_le : f.ker ≤ f.comap Q₂ := fun x hx ↦ by
      rw [KrasnerMNHom.mem_comap, KrasnerMNHom.mem_ker.mp hx]
      exact Q₂.zero_mem
    exact ⟨e, δ.mono hker_le he⟩
  · rcases habs₂ (f ∘ a) hfa0 ha with ⟨e, he⟩
    refine ⟨e, ?_⟩
    rw [hf Q₂, KrasnerMNHom.mem_comap, map_gIter_hom]
    exact he

/-- Epimorphic image of a $(t, n)$-absorbing $\delta$-semiprimary hyperideal containing `f.ker`
along a surjective $\delta\delta'$-homomorphism is $(t, n)$-absorbing $\delta'$-semiprimary. -/
theorem theorem_2_34_iii {δ : HyperidealExpansion m n G₁} {δ' : HyperidealExpansion m n G₂}
    {f : KrasnerMNHom m n G₁ G₂} (hf : IsDeltaHom δ δ' f) (hs : Function.Surjective f)
    {t : ℕ} {Q₁ : Hyperideal m n G₁} (hker : f.ker ≤ Q₁)
    (hQ₁ : IsTNAbsorbingDeltaSemiprimary δ t Q₁) :
    IsTNAbsorbingDeltaSemiprimary δ' t (f.map hs Q₁) := by
  rcases hQ₁ with ⟨ht, hn, hne₁, habs₁⟩
  have hne_map : f.map hs Q₁ ≠ ⊤ := by
    rw [Hyperideal.ne_top_iff_one_not_mem]
    intro h1
    rw [← f.map_one, ← KrasnerMNHom.mem_comap, f.comap_map_eq_of_ker_le hs hker] at h1
    exact Hyperideal.ne_top_iff_one_not_mem.mp hne₁ h1
  refine ⟨ht, hn, hne_map, fun b hb ↦ ?_⟩
  choose a ha using fun i ↦ hs (b i)
  have hb_eq : b = f ∘ a := funext fun i ↦ (ha i).symm
  have haQ₁ : gIter (m := m) (n := n) t a ∈ Q₁ := by
    rw [← f.comap_map_eq_of_ker_le hs hker, KrasnerMNHom.mem_comap, map_gIter_hom, ← hb_eq]
    exact hb
  rcases habs₁ a haQ₁ with ⟨e, he⟩
  refine ⟨e, ?_⟩
  rw [hf.map_eq_of_surjective hs hker, hb_eq,
    show (f ∘ a) ∘ e = f ∘ (a ∘ e) from rfl, ← map_gIter_hom]
  exact KrasnerMNHom.mem_map.mpr ⟨_, he, rfl⟩

/-- Epimorphic image of a weakly $(t, n)$-absorbing $\delta$-semiprimary hyperideal containing
`f.ker` along a surjective $\delta\delta'$-homomorphism is weakly $(t, n)$-absorbing
$\delta'$-semiprimary. -/
theorem theorem_2_34_iii_weakly {δ : HyperidealExpansion m n G₁} {δ' : HyperidealExpansion m n G₂}
    {f : KrasnerMNHom m n G₁ G₂} (hf : IsDeltaHom δ δ' f) (hs : Function.Surjective f)
    {t : ℕ} {Q₁ : Hyperideal m n G₁} (hker : f.ker ≤ Q₁)
    (hQ₁ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q₁) :
    IsWeaklyTNAbsorbingDeltaSemiprimary δ' t (f.map hs Q₁) := by
  rcases hQ₁ with ⟨ht, hn, hne₁, habs₁⟩
  have hne_map : f.map hs Q₁ ≠ ⊤ := by
    rw [Hyperideal.ne_top_iff_one_not_mem]
    intro h1
    rw [← f.map_one, ← KrasnerMNHom.mem_comap, f.comap_map_eq_of_ker_le hs hker] at h1
    exact Hyperideal.ne_top_iff_one_not_mem.mp hne₁ h1
  refine ⟨ht, hn, hne_map, fun b hb0 hb ↦ ?_⟩
  choose a ha using fun i ↦ hs (b i)
  have hb_eq : b = f ∘ a := funext fun i ↦ (ha i).symm
  have ha0 : gIter (m := m) (n := n) t a ≠ 0 := by
    intro h0
    apply hb0
    rw [hb_eq, ← map_gIter_hom, h0, f.map_zero]
  have haQ₁ : gIter (m := m) (n := n) t a ∈ Q₁ := by
    rw [← f.comap_map_eq_of_ker_le hs hker, KrasnerMNHom.mem_comap, map_gIter_hom, ← hb_eq]
    exact hb
  rcases habs₁ a ha0 haQ₁ with ⟨e, he⟩
  refine ⟨e, ?_⟩
  rw [hf.map_eq_of_surjective hs hker, hb_eq,
    show (f ∘ a) ∘ e = f ∘ (a ∘ e) from rfl, ← map_gIter_hom]
  exact KrasnerMNHom.mem_map.mpr ⟨_, he, rfl⟩

/-- Bundled three-part transfer theorem along $\delta\delta'$-homomorphisms. -/
theorem theorem_2_34 {δ : HyperidealExpansion m n G₁} {δ' : HyperidealExpansion m n G₂}
    {f : KrasnerMNHom m n G₁ G₂} (hf : IsDeltaHom δ δ' f) (t : ℕ) :
    (∀ Q₂ : Hyperideal m n G₂,
      IsTNAbsorbingDeltaSemiprimary δ' t Q₂ →
      IsTNAbsorbingDeltaSemiprimary δ t (f.comap Q₂)) ∧
    (∀ Q₂ : Hyperideal m n G₂,
      IsWeaklyTNAbsorbingDeltaSemiprimary δ' t Q₂ →
      IsWeaklyTNAbsorbingDeltaSemiprimary δ t f.ker →
      IsWeaklyTNAbsorbingDeltaSemiprimary δ t (f.comap Q₂)) ∧
    (∀ (hs : Function.Surjective f) (Q₁ : Hyperideal m n G₁),
      f.ker ≤ Q₁ →
      (IsTNAbsorbingDeltaSemiprimary δ t Q₁ →
        IsTNAbsorbingDeltaSemiprimary δ' t (f.map hs Q₁)) ∧
      (IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q₁ →
        IsWeaklyTNAbsorbingDeltaSemiprimary δ' t (f.map hs Q₁))) :=
  ⟨fun _ h ↦ theorem_2_34_i hf h,
   fun _ hQ₂ hker ↦ theorem_2_34_ii hf hQ₂ hker,
   fun hs _ hker ↦ ⟨theorem_2_34_iii hf hs hker, theorem_2_34_iii_weakly hf hs hker⟩⟩

/-- Quotient descent: if `P ≤ Q` and `Q` is $(t, n)$-absorbing $\delta$-semiprimary in `G`, then
`mapIdeal P Q` is $(t, n)$-absorbing `(quotientExpansion δ P)`-semiprimary in
`QuotientHyperring P`. -/
theorem theorem_2_35 {G : Type*} [CommKrasnerMNHyperring m n G]
    {δ : HyperidealExpansion m n G} {t : ℕ} {P Q : Hyperideal m n G}
    (hPQ : P ≤ Q) (hQ : IsTNAbsorbingDeltaSemiprimary δ t Q) :
    IsTNAbsorbingDeltaSemiprimary (quotientExpansion δ P) t (QuotientHyperring.mapIdeal P Q) := by
  rw [QuotientHyperring.mapIdeal_def]
  exact theorem_2_34_iii (isDeltaHom_mkHom_quotientExpansion δ P)
    (QuotientHyperring.mkHom_surjective P) (by rwa [QuotientHyperring.ker_mkHom]) hQ

/-- Repaired subhyperring restriction: if `S` is a subhyperring of `G` with `¬ (S ⊆ Q)`, `Q` is
$(t, n)$-absorbing $\delta$-semiprimary, and `δS` on `↥S` satisfies `S.restrict (δ Q) ≤ δS
(S.restrict Q)`, then `S.restrict Q` is $(t, n)$-absorbing `δS`-semiprimary. -/
theorem theorem_2_36_repaired {G : Type*} [CommKrasnerMNHyperring m n G]
    {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (S : Subhyperring m n G) (hSQ : ¬ ((S : Set G) ⊆ (Q : Set G)))
    (δS : HyperidealExpansion m n ↥S)
    (hcompat : S.restrict (δ Q) ≤ δS (S.restrict Q))
    (hQ : IsTNAbsorbingDeltaSemiprimary δ t Q) :
    IsTNAbsorbingDeltaSemiprimary δS t (S.restrict Q) := by
  rcases hQ with ⟨ht, hn, _, habs⟩
  refine ⟨ht, hn, S.restrict_ne_top_of_not_subset hSQ, fun a ha ↦ ?_⟩
  rw [Subhyperring.mem_restrict, S.coe_gIter] at ha
  rcases habs (fun i ↦ (a i : G)) ha with ⟨e, he⟩
  refine ⟨e, hcompat ?_⟩
  rw [Subhyperring.mem_restrict, S.coe_gIter]
  exact he

/-- Unconditional subhyperring restriction for `delta0` ($(t, n)$-absorbing hyperideals). -/
theorem theorem_2_36_delta0 {G : Type*} [CommKrasnerMNHyperring m n G]
    {t : ℕ} {Q : Hyperideal m n G} (S : Subhyperring m n G)
    (hSQ : ¬ ((S : Set G) ⊆ (Q : Set G))) (hQ : IsTNAbsorbing t Q) :
    IsTNAbsorbing t (S.restrict Q) :=
  theorem_2_36_repaired (δ := delta0) S hSQ delta0 le_rfl (by simpa using hQ)

end HomQuotientSub

/-! ### Section 2: Binary and Finite Direct Products (`main.tex:195-207`, `457-475`) -/

section ProductAbsorption

/-- Repaired binary Cartesian-product characterization in arity `n = 2` (`1 ≤ t`, arbitrary
`m ≥ 2`): if `prodHyperideal Q₁ Q₂` is $(t + 1, 2)$-absorbing `(prodExpansion δ₁ δ₂)`-semiprimary on
`G₁ × G₂`, then either `Q₁` is $(t + 1, 2)$-absorbing `δ₁`-semiprimary and `δ₂ Q₂ = ⊤`, or `Q₂` is
$(t + 1, 2)$-absorbing `δ₂`-semiprimary and `δ₁ Q₁ = ⊤`, or `Q₁` and `Q₂` are $(t, 2)$-absorbing
`δ₁`- and `δ₂`-semiprimary. -/
theorem theorem_2_8_repaired {m : ℕ} {G₁ G₂ : Type*}
    [CommKrasnerMNHyperring m 2 G₁] [CommKrasnerMNHyperring m 2 G₂]
    {δ₁ : HyperidealExpansion m 2 G₁} {δ₂ : HyperidealExpansion m 2 G₂}
    {t : ℕ} (ht : 1 ≤ t) {Q₁ : Hyperideal m 2 G₁} {Q₂ : Hyperideal m 2 G₂}
    (hQ : IsTNAbsorbingDeltaSemiprimary (prodExpansion δ₁ δ₂) (t + 1) (prodHyperideal Q₁ Q₂)) :
    (IsTNAbsorbingDeltaSemiprimary δ₁ (t + 1) Q₁ ∧ δ₂ Q₂ = ⊤) ∨
    (IsTNAbsorbingDeltaSemiprimary δ₂ (t + 1) Q₂ ∧ δ₁ Q₁ = ⊤) ∨
    (IsTNAbsorbingDeltaSemiprimary δ₁ t Q₁ ∧ IsTNAbsorbingDeltaSemiprimary δ₂ t Q₂) := by
  have hne_or : Q₁ ≠ ⊤ ∨ Q₂ ≠ ⊤ := prodHyperideal_ne_top_iff.mp hQ.2.2.1
  have hleft_of_ne : Q₁ ≠ ⊤ → IsTNAbsorbingDeltaSemiprimary δ₁ (t + 1) Q₁ := by
    intro hQ₁_ne
    refine ⟨by omega, by decide, hQ₁_ne, fun a ha ↦ ?_⟩
    have hprod_mem : gIter (m := m) (n := 2) (t + 1) (fun i ↦ (a i, (0 : G₂))) ∈
        prodHyperideal Q₁ Q₂ := by
      rw [prod_gIter, mem_prodHyperideal]
      refine ⟨ha, ?_⟩
      rw [gIter_const, binPow_succ, binMul_zero]
      exact Q₂.zero_mem
    rcases hQ.2.2.2 (fun i ↦ (a i, 0)) hprod_mem with ⟨e, he⟩
    rw [prodExpansion_prodHyperideal, mem_prodHyperideal, prod_gIter] at he
    exact ⟨e, he.1⟩
  have hright_of_ne : Q₂ ≠ ⊤ → IsTNAbsorbingDeltaSemiprimary δ₂ (t + 1) Q₂ := by
    intro hQ₂_ne
    refine ⟨by omega, by decide, hQ₂_ne, fun b hb ↦ ?_⟩
    have hprod_mem : gIter (m := m) (n := 2) (t + 1) (fun i ↦ ((0 : G₁), b i)) ∈
        prodHyperideal Q₁ Q₂ := by
      rw [prod_gIter, mem_prodHyperideal]
      refine ⟨?_, hb⟩
      rw [gIter_const, binPow_succ, binMul_zero]
      exact Q₁.zero_mem
    rcases hQ.2.2.2 (fun i ↦ (0, b i)) hprod_mem with ⟨e, he⟩
    rw [prodExpansion_prodHyperideal, mem_prodHyperideal, prod_gIter] at he
    exact ⟨e, he.2⟩
  by_cases hδ₂ : δ₂ Q₂ = ⊤
  · by_cases hQ₁_ne : Q₁ ≠ ⊤
    · exact Or.inl ⟨hleft_of_ne hQ₁_ne, hδ₂⟩
    · have hQ₁_top : Q₁ = ⊤ := not_ne_iff.mp hQ₁_ne
      have hQ₂_ne : Q₂ ≠ ⊤ := hne_or.resolve_left hQ₁_ne
      exact Or.inr (Or.inl ⟨hright_of_ne hQ₂_ne, by simp [hQ₁_top]⟩)
  · by_cases hδ₁ : δ₁ Q₁ = ⊤
    · exact Or.inr (Or.inl ⟨hright_of_ne (δ₂.ne_top_of_apply_ne_top hδ₂), hδ₁⟩)
    · right; right
      have hQ₁_ne : Q₁ ≠ ⊤ := δ₁.ne_top_of_apply_ne_top hδ₁
      have hQ₂_ne : Q₂ ≠ ⊤ := δ₂.ne_top_of_apply_ne_top hδ₂
      have habs_prod := (isTNAbsorbingDeltaSemiprimary_iff_finsetProd.mp hQ).2.2
      refine ⟨?_, ?_⟩
      · rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd]
        refine ⟨ht, hQ₁_ne, fun a ha ↦ ?_⟩
        let N := t * (2 - 1) + 1
        let M := (t + 1) * (2 - 1) + 1
        have hMN : M = N + 1 := by simp [M, N]
        let jLast : Fin M := ⟨N, by omega⟩
        let emb : Fin N → Fin M := fun i ↦ ⟨i.1, by have := i.2; omega⟩
        have hinj : Function.Injective emb :=
          fun i₁ i₂ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
        let x : Fin M → G₁ × G₂ := fun k ↦
          if hk : k.1 < N then (a ⟨k.1, hk⟩, 1) else (1, 0)
        have himg_init : (Finset.univ.erase jLast).image (fun k : Fin M ↦ k) =
            Finset.univ.erase jLast := Finset.image_id
        have huniv_M : (Finset.univ : Finset (Fin M)) =
            insert jLast ((Finset.univ : Finset (Fin N)).image emb) := by
          ext k
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff,
            jLast, emb, Fin.ext_iff]
          by_cases hk : k.1 = N
          · exact Or.inl hk
          · exact Or.inr ⟨⟨k.1, by have := k.2; omega⟩, rfl⟩
        have hnot_mem_img : jLast ∉ (Finset.univ : Finset (Fin N)).image emb := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, jLast, emb, Fin.ext_iff]
          rintro ⟨i, hi⟩; have := i.2; omega
        have hx_prod : finsetProd (m := m) (n := 2) Finset.univ x ∈ prodHyperideal Q₁ Q₂ := by
          rw [prod_finsetProd, mem_prodHyperideal, huniv_M,
            finsetProd_insert hnot_mem_img, finsetProd_insert hnot_mem_img,
            finsetProd_image (fun _ _ _ _ h ↦ hinj h),
            finsetProd_image (fun _ _ _ _ h ↦ hinj h)]
          have hxj : x jLast = (1, 0) := by simp [x, jLast]
          have hx_emb1 : finsetProd (m := m) (n := 2) Finset.univ (fun i ↦ (x (emb i)).1) =
              finsetProd (m := m) (n := 2) Finset.univ a :=
            finsetProd_congr rfl fun i _ ↦ by simp [x, emb, i.2]
          rw [hxj, hx_emb1, one_binMul, zero_binMul]
          exact ⟨ha, Q₂.zero_mem⟩
        rcases habs_prod x hx_prod with ⟨S, hcardS, hSx⟩
        rw [prodExpansion_prodHyperideal, mem_prodHyperideal, prod_finsetProd] at hSx
        have hjLast_mem : jLast ∈ S := by
          by_contra hnot_S
          have hS2 : finsetProd (m := m) (n := 2) S (fun k ↦ (x k).2) = 1 := by
            have hcongr : finsetProd (m := m) (n := 2) S (fun k ↦ (x k).2) =
                finsetProd (m := m) (n := 2) S (fun _ ↦ (1 : G₂)) :=
              finsetProd_congr rfl fun k hk ↦ by
                have hklt : k.1 < N := by
                  have hne : k ≠ jLast := fun h ↦ hnot_S (h ▸ hk)
                  have := k.2
                  have : k.1 ≠ N := fun h ↦ hne (Fin.ext h)
                  omega
                simp [x, hklt]
            rw [hcongr, finsetProd_const_one]
          rw [hS2] at hSx
          exact hδ₂ (Hyperideal.eq_top_iff_one_mem.mpr hSx.2)
        let T : Finset (Fin N) := Finset.univ.filter fun i ↦ emb i ∈ S.erase jLast
        have himg_T : T.image emb = S.erase jLast := by
          ext k
          simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk
            have hklt : k.1 < N := by
              have hne : k ≠ jLast := (Finset.mem_erase.mp hk).1
              have := k.2
              have : k.1 ≠ N := fun h ↦ hne (Fin.ext h)
              omega
            exact ⟨⟨k.1, hklt⟩, by simpa [emb] using hk, Fin.ext rfl⟩
        have hcardT : T.card = (t - 1) * (2 - 1) + 1 := by
          have hc1 : (T.image emb).card = T.card := Finset.card_image_of_injective T hinj
          rw [himg_T, Finset.card_erase_of_mem hjLast_mem] at hc1
          omega
        refine ⟨T, hcardT, ?_⟩
        have hS_ins : S = insert jLast (T.image emb) := by
          rw [himg_T, Finset.insert_erase hjLast_mem]
        have hnot_T : jLast ∉ T.image emb := by
          rw [himg_T]; exact Finset.notMem_erase jLast S
        have hSx1 : finsetProd (m := m) (n := 2) S (fun i ↦ (x i).1) ∈ δ₁ Q₁ := hSx.1
        rw [hS_ins, finsetProd_insert hnot_T,
          finsetProd_image (fun _ _ _ _ h ↦ hinj h)] at hSx1
        have hxj1 : (x jLast).1 = 1 := by simp [x, jLast]
        have hTa : finsetProd (m := m) (n := 2) T (fun i ↦ (x (emb i)).1) =
            finsetProd (m := m) (n := 2) T a :=
          finsetProd_congr rfl fun i _ ↦ by simp [x, emb, i.2]
        rw [hxj1, one_binMul, hTa] at hSx1
        exact hSx1
      · rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd]
        refine ⟨ht, hQ₂_ne, fun b hb ↦ ?_⟩
        let N := t * (2 - 1) + 1
        let M := (t + 1) * (2 - 1) + 1
        have hMN : M = N + 1 := by simp [M, N]
        let jLast : Fin M := ⟨N, by omega⟩
        let emb : Fin N → Fin M := fun i ↦ ⟨i.1, by have := i.2; omega⟩
        have hinj : Function.Injective emb :=
          fun i₁ i₂ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
        let x : Fin M → G₁ × G₂ := fun k ↦
          if hk : k.1 < N then (1, b ⟨k.1, hk⟩) else (0, 1)
        have huniv_M : (Finset.univ : Finset (Fin M)) =
            insert jLast ((Finset.univ : Finset (Fin N)).image emb) := by
          ext k
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff,
            jLast, emb, Fin.ext_iff]
          by_cases hk : k.1 = N
          · exact Or.inl hk
          · exact Or.inr ⟨⟨k.1, by have := k.2; omega⟩, rfl⟩
        have hnot_mem_img : jLast ∉ (Finset.univ : Finset (Fin N)).image emb := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, jLast, emb, Fin.ext_iff]
          rintro ⟨i, hi⟩; have := i.2; omega
        have hx_prod : finsetProd (m := m) (n := 2) Finset.univ x ∈ prodHyperideal Q₁ Q₂ := by
          rw [prod_finsetProd, mem_prodHyperideal, huniv_M,
            finsetProd_insert hnot_mem_img, finsetProd_insert hnot_mem_img,
            finsetProd_image (fun _ _ _ _ h ↦ hinj h),
            finsetProd_image (fun _ _ _ _ h ↦ hinj h)]
          have hxj : x jLast = (0, 1) := by simp [x, jLast]
          have hx_emb2 : finsetProd (m := m) (n := 2) Finset.univ (fun i ↦ (x (emb i)).2) =
              finsetProd (m := m) (n := 2) Finset.univ b :=
            finsetProd_congr rfl fun i _ ↦ by simp [x, emb, i.2]
          rw [hxj, hx_emb2, zero_binMul, one_binMul]
          exact ⟨Q₁.zero_mem, hb⟩
        rcases habs_prod x hx_prod with ⟨S, hcardS, hSx⟩
        rw [prodExpansion_prodHyperideal, mem_prodHyperideal, prod_finsetProd] at hSx
        have hjLast_mem : jLast ∈ S := by
          by_contra hnot_S
          have hS1 : finsetProd (m := m) (n := 2) S (fun k ↦ (x k).1) = 1 := by
            have hcongr : finsetProd (m := m) (n := 2) S (fun k ↦ (x k).1) =
                finsetProd (m := m) (n := 2) S (fun _ ↦ (1 : G₁)) :=
              finsetProd_congr rfl fun k hk ↦ by
                have hklt : k.1 < N := by
                  have hne : k ≠ jLast := fun h ↦ hnot_S (h ▸ hk)
                  have := k.2
                  have : k.1 ≠ N := fun h ↦ hne (Fin.ext h)
                  omega
                simp [x, hklt]
            rw [hcongr, finsetProd_const_one]
          rw [hS1] at hSx
          exact hδ₁ (Hyperideal.eq_top_iff_one_mem.mpr hSx.1)
        let T : Finset (Fin N) := Finset.univ.filter fun i ↦ emb i ∈ S.erase jLast
        have himg_T : T.image emb = S.erase jLast := by
          ext k
          simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk
            have hklt : k.1 < N := by
              have hne : k ≠ jLast := (Finset.mem_erase.mp hk).1
              have := k.2
              have : k.1 ≠ N := fun h ↦ hne (Fin.ext h)
              omega
            exact ⟨⟨k.1, hklt⟩, by simpa [emb] using hk, Fin.ext rfl⟩
        have hcardT : T.card = (t - 1) * (2 - 1) + 1 := by
          have hc1 : (T.image emb).card = T.card := Finset.card_image_of_injective T hinj
          rw [himg_T, Finset.card_erase_of_mem hjLast_mem] at hc1
          omega
        refine ⟨T, hcardT, ?_⟩
        have hS_ins : S = insert jLast (T.image emb) := by
          rw [himg_T, Finset.insert_erase hjLast_mem]
        have hnot_T : jLast ∉ T.image emb := by
          rw [himg_T]; exact Finset.notMem_erase jLast S
        have hSx2 : finsetProd (m := m) (n := 2) S (fun i ↦ (x i).2) ∈ δ₂ Q₂ := hSx.2
        rw [hS_ins, finsetProd_insert hnot_T,
          finsetProd_image (fun _ _ _ _ h ↦ hinj h)] at hSx2
        have hxj2 : (x jLast).2 = 1 := by simp [x, jLast]
        have hTb : finsetProd (m := m) (n := 2) T (fun i ↦ (x (emb i)).2) =
            finsetProd (m := m) (n := 2) T b :=
          finsetProd_congr rfl fun i _ ↦ by simp [x, emb, i.2]
        rw [hxj2, one_binMul, hTb] at hSx2
        exact hSx2

/-- Repaired finite-product characterization of $(2, 2)$-absorbing $\delta$-semiprimary product
hyperideals across any nonempty finite family `G : ι → Type*`: either there is a factor `u` such
that `Q u` is $(2, 2)$-absorbing `δ u`-semiprimary and `δ i (Q i) = ⊤` for all `i ≠ u`, or there
are two distinct factors `u ≠ v` such that `Q u` and `Q v` are $(1, 2)$-absorbing `δ u`- and `δ v`-
semiprimary and `δ i (Q i) = ⊤` for all `i ≠ u, v`. -/
theorem theorem_2_9_repaired {m : ℕ} {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, CommKrasnerMNHyperring m 2 (G i)]
    {δ : ∀ i, HyperidealExpansion m 2 (G i)} {Q : ∀ i, Hyperideal m 2 (G i)}
    (hQ : IsTNAbsorbingDeltaSemiprimary (piExpansion δ) 2 (piHyperideal Q)) :
    (∃ u : ι, IsTNAbsorbingDeltaSemiprimary (δ u) 2 (Q u) ∧ ∀ i, i ≠ u → δ i (Q i) = ⊤) ∨
    (∃ u v : ι, u ≠ v ∧
      IsTNAbsorbingDeltaSemiprimary (δ u) 1 (Q u) ∧
      IsTNAbsorbingDeltaSemiprimary (δ v) 1 (Q v) ∧
      ∀ i, i ≠ u → i ≠ v → δ i (Q i) = ⊤) := by
  classical
  cases nonempty_fintype ι
  let Bad : Finset ι := Finset.univ.filter fun i ↦ δ i (Q i) ≠ ⊤
  have habs_pi := (isTNAbsorbingDeltaSemiprimary_iff_finsetProd.mp hQ).2.2
  have hsingle_abs : ∀ u : ι, Q u ≠ ⊤ → IsTNAbsorbingDeltaSemiprimary (δ u) 2 (Q u) := by
    intro u hQu_ne
    refine ⟨by decide, by decide, hQu_ne, fun a ha ↦ ?_⟩
    let x : Fin 3 → ∀ j, G j := fun k ↦ Function.update (0 : ∀ j, G j) u (a k)
    have hx_mem : gIter (m := m) (n := 2) 2 x ∈ piHyperideal Q := by
      rw [mem_piHyperideal]
      intro j
      rw [Pi.gIter_apply]
      by_cases hju : j = u
      · subst hju; simpa [x] using ha
      · simp only [x, Function.update_of_ne hju, Pi.zero_apply]
        rw [gIter_const, binPow_succ, binMul_zero]
        exact (Q j).zero_mem
    rcases hQ.2.2.2 x hx_mem with ⟨e, he⟩
    rw [piExpansion_piHyperideal, mem_piHyperideal] at he
    have heu := he u
    rw [Pi.gIter_apply] at heu
    have heu_eq : (fun j ↦ (x ∘ ⇑e) j u) = a ∘ e := by funext j; simp [x]
    exact ⟨e, by rwa [heu_eq] at heu⟩
  have hcard_le_two : Bad.card ≤ 2 := by
    by_contra hgt
    have hge3 : 2 < Bad.card := by omega
    rcases Finset.one_lt_card.mp (by omega : 1 < Bad.card) with ⟨i₁, hi₁, i₂, hi₂, h12⟩
    have hcard_er : 0 < ((Bad.erase i₁).erase i₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hi₂⟩),
        Finset.card_erase_of_mem hi₁]
      omega
    rcases Finset.card_pos.mp hcard_er with ⟨i₃, hi₃_er⟩
    have h32 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃_er).1
    have h31 : i₃ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi₃_er)).1
    have hi₃ : i₃ ∈ Bad := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃_er)
    have hne₁ : δ i₁ (Q i₁) ≠ ⊤ := (Finset.mem_filter.mp hi₁).2
    have hne₂ : δ i₂ (Q i₂) ≠ ⊤ := (Finset.mem_filter.mp hi₂).2
    have hne₃ : δ i₃ (Q i₃) ≠ ⊤ := (Finset.mem_filter.mp hi₃).2
    let x₀ : ∀ j, G j := fun j ↦ if j = i₂ ∨ j = i₃ then 1 else 0
    let x₁ : ∀ j, G j := fun j ↦ if j = i₁ ∨ j = i₃ then 1 else 0
    let x₂ : ∀ j, G j := fun j ↦ if j = i₁ ∨ j = i₂ then 1 else 0
    have hx_zero : finsetProd (m := m) (n := 2) Finset.univ ![x₀, x₁, x₂] ∈ piHyperideal Q := by
      rw [mem_piHyperideal]
      intro j
      have hfn : (fun k : Fin 3 ↦ ![x₀, x₁, x₂] k j) = ![x₀ j, x₁ j, x₂ j] := by
        funext k; fin_cases k <;> rfl
      rw [Pi.finsetProd_apply, hfn, ← gIter_eq_finsetProd (k := 2), gIter_two_two_eq_binMul]
      rcases eq_or_ne j i₁ with rfl | hj1
      · have h0 : x₀ j = 0 := by simp [x₀]; tauto
        rw [h0, zero_binMul, zero_binMul]; exact (Q j).zero_mem
      · rcases eq_or_ne j i₂ with rfl | hj2
        · have h0 : x₁ j = 0 := by simp [x₁]; tauto
          rw [h0, binMul_zero, zero_binMul]; exact (Q j).zero_mem
        · rcases eq_or_ne j i₃ with rfl | hj3
          · have h0 : x₂ j = 0 := by simp [x₂]; tauto
            rw [h0, binMul_zero]; exact (Q j).zero_mem
          · have h0 : x₀ j = 0 := by simp [x₀, hj2, hj3]
            rw [h0, zero_binMul, zero_binMul]; exact (Q j).zero_mem
    rcases habs_pi ![x₀, x₁, x₂] hx_zero with ⟨S, hcardS, hS⟩
    rw [piExpansion_piHyperideal, mem_piHyperideal] at hS
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]; simp [hcardS]
    rcases Finset.card_eq_one.mp hcompl with ⟨k, hk⟩
    have hS_eq : S = Finset.univ.erase k := by
      ext r
      have hr : r ∈ Finset.univ \ S ↔ r = k := by rw [hk, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr
      simp [Finset.mem_erase, not_iff_comm.mp hr]
    rw [hS_eq] at hS
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk_cases with rfl | rfl | rfl
    · have h1 := hS i₁
      have her : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      rw [her, Pi.finsetProd_apply, finsetProd_insert (by decide), finsetProd_singleton] at h1
      have hx1 : x₁ i₁ = 1 := by simp [x₁]
      have hx2 : x₂ i₁ = 1 := by simp [x₂]
      rw [show (![x₀, x₁, x₂] : Fin 3 → _) 1 i₁ = x₁ i₁ from rfl,
          show (![x₀, x₁, x₂] : Fin 3 → _) 2 i₁ = x₂ i₁ from rfl,
          hx1, hx2, one_binMul] at h1
      exact hne₁ (Hyperideal.eq_top_iff_one_mem.mpr h1)
    · have h2 := hS i₂
      have her : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
      rw [her, Pi.finsetProd_apply, finsetProd_insert (by decide), finsetProd_singleton] at h2
      have hx0 : x₀ i₂ = 1 := by simp [x₀]
      have hx2 : x₂ i₂ = 1 := by simp [x₂]
      rw [show (![x₀, x₁, x₂] : Fin 3 → _) 0 i₂ = x₀ i₂ from rfl,
          show (![x₀, x₁, x₂] : Fin 3 → _) 2 i₂ = x₂ i₂ from rfl,
          hx0, hx2, one_binMul] at h2
      exact hne₂ (Hyperideal.eq_top_iff_one_mem.mpr h2)
    · have h3 := hS i₃
      have her : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
      rw [her, Pi.finsetProd_apply, finsetProd_insert (by decide), finsetProd_singleton] at h3
      have hx0 : x₀ i₃ = 1 := by simp [x₀]
      have hx1 : x₁ i₃ = 1 := by simp [x₁]
      rw [show (![x₀, x₁, x₂] : Fin 3 → _) 0 i₃ = x₀ i₃ from rfl,
          show (![x₀, x₁, x₂] : Fin 3 → _) 1 i₃ = x₁ i₃ from rfl,
          hx0, hx1, one_binMul] at h3
      exact hne₃ (Hyperideal.eq_top_iff_one_mem.mpr h3)
  have hpair_abs : ∀ (u v : ι), u ≠ v → δ v (Q v) ≠ ⊤ → δ u (Q u) ≠ ⊤ →
      IsTNAbsorbingDeltaSemiprimary (δ u) 1 (Q u) := by
    intro u v huv hδv hδu
    rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd]
    refine ⟨le_rfl, (δ u).ne_top_of_apply_ne_top hδu, fun a ha ↦ ?_⟩
    let y₀ : ∀ j, G j := fun j ↦
      if hju : j = u then hju ▸ a 0 else if j = v then 1 else 0
    let y₁ : ∀ j, G j := fun j ↦
      if hju : j = u then hju ▸ a 1 else if j = v then 1 else 0
    let y₂ : ∀ j, G j := fun j ↦
      if j = u then 1 else 0
    have hy_mem : finsetProd (m := m) (n := 2) Finset.univ ![y₀, y₁, y₂] ∈ piHyperideal Q := by
      rw [mem_piHyperideal]
      intro j
      have hfn : (fun k : Fin 3 ↦ ![y₀, y₁, y₂] k j) = ![y₀ j, y₁ j, y₂ j] := by
        funext k; fin_cases k <;> rfl
      rw [Pi.finsetProd_apply, hfn, ← gIter_eq_finsetProd (k := 2), gIter_two_two_eq_binMul]
      by_cases hju : j = u
      · rw [hju]
        have hy0u : y₀ u = a 0 := by simp [y₀]
        have hy1u : y₁ u = a 1 := by simp [y₁]
        have hy2u : y₂ u = 1 := by simp [y₂]
        rw [hy0u, hy1u, hy2u, binMul_one]
        have ha_eq : finsetProd (m := m) (n := 2) Finset.univ a =
            binMul (m := m) (n := 2) (a 0) (a 1) := by
          have : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
          rw [this, finsetProd_insert (by decide), finsetProd_singleton]
        rwa [← ha_eq]
      · have hy2j : y₂ j = 0 := by simp [y₂, hju]
        rw [hy2j, binMul_zero]
        exact (Q j).zero_mem
    rcases habs_pi ![y₀, y₁, y₂] hy_mem with ⟨S, hcardS, hS⟩
    rw [piExpansion_piHyperideal, mem_piHyperideal] at hS
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]; simp [hcardS]
    rcases Finset.card_eq_one.mp hcompl with ⟨k, hk⟩
    have hS_eq : S = Finset.univ.erase k := by
      ext r
      have hr : r ∈ Finset.univ \ S ↔ r = k := by rw [hk, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr
      simp [Finset.mem_erase, not_iff_comm.mp hr]
    rw [hS_eq] at hS
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk_cases with rfl | rfl | rfl
    · refine ⟨{1}, by decide, ?_⟩
      rw [finsetProd_singleton]
      have hu1 := hS u
      have her : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      rw [her, Pi.finsetProd_apply, finsetProd_insert (by decide), finsetProd_singleton] at hu1
      have hy1u : (![y₀, y₁, y₂] : Fin 3 → _) 1 u = a 1 := by simp [y₁]
      have hy2u : (![y₀, y₁, y₂] : Fin 3 → _) 2 u = 1 := by simp [y₂]
      rw [hy1u, hy2u, binMul_one] at hu1
      exact hu1
    · refine ⟨{0}, by decide, ?_⟩
      rw [finsetProd_singleton]
      have hu0 := hS u
      have her : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
      rw [her, Pi.finsetProd_apply, finsetProd_insert (by decide), finsetProd_singleton] at hu0
      have hy0u : (![y₀, y₁, y₂] : Fin 3 → _) 0 u = a 0 := by simp [y₀]
      have hy2u : (![y₀, y₁, y₂] : Fin 3 → _) 2 u = 1 := by simp [y₂]
      rw [hy0u, hy2u, binMul_one] at hu0
      exact hu0
    · exfalso
      have hv := hS v
      have her : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
      rw [her, Pi.finsetProd_apply, finsetProd_insert (by decide), finsetProd_singleton] at hv
      have hy0v : (![y₀, y₁, y₂] : Fin 3 → _) 0 v = 1 := by simp [y₀, huv.symm]
      have hy1v : (![y₀, y₁, y₂] : Fin 3 → _) 1 v = 1 := by simp [y₁, huv.symm]
      rw [hy0v, hy1v, one_binMul] at hv
      exact hδv (Hyperideal.eq_top_iff_one_mem.mpr hv)
  have hBad_cases : Bad.card = 0 ∨ Bad.card = 1 ∨ Bad.card = 2 := by omega
  rcases hBad_cases with hc0 | hc1 | hc2
  · have hBad_emp : Bad = ∅ := Finset.card_eq_zero.mp hc0
    have hall_top : ∀ i, δ i (Q i) = ⊤ := by
      intro i
      by_contra hne
      have hi : i ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hBad_emp] at hi
      exact Finset.notMem_empty i hi
    rcases (piHyperideal_ne_top_iff.mp hQ.2.2.1) with ⟨u, hQu⟩
    exact Or.inl ⟨u, hsingle_abs u hQu, fun i _ ↦ hall_top i⟩
  · rcases Finset.card_eq_one.mp hc1 with ⟨u, hu_eq⟩
    have hu_mem : u ∈ Bad := hu_eq ▸ Finset.mem_singleton_self u
    have hδu_ne : δ u (Q u) ≠ ⊤ := (Finset.mem_filter.mp hu_mem).2
    refine Or.inl ⟨u, hsingle_abs u ((δ u).ne_top_of_apply_ne_top hδu_ne), fun i hiu ↦ ?_⟩
    by_contra hne
    have hi : i ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hu_eq, Finset.mem_singleton] at hi
    exact hiu hi
  · rcases Finset.card_eq_two.mp hc2 with ⟨u, v, huv, huv_eq⟩
    have hu_mem : u ∈ Bad := by rw [huv_eq]; simp
    have hv_mem : v ∈ Bad := by rw [huv_eq]; simp
    have hδu : δ u (Q u) ≠ ⊤ := (Finset.mem_filter.mp hu_mem).2
    have hδv : δ v (Q v) ≠ ⊤ := (Finset.mem_filter.mp hv_mem).2
    refine Or.inr ⟨u, v, huv, hpair_abs u v huv hδv hδu,
      hpair_abs v u huv.symm hδu hδv, fun i hiu hiv ↦ ?_⟩
    by_contra hne
    have hi : i ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [huv_eq] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hiu rfl
    · exact hiv (Finset.mem_singleton.mp hi')

/-- Specialization of `theorem_2_9_repaired` to `Fin (1 * (2 - 1) + 1)` (`t = 1, n = 2`). -/
theorem theorem_2_9_repaired_two_factors {m : ℕ}
    {G : Fin (1 * (2 - 1) + 1) → Type*} [∀ i, CommKrasnerMNHyperring m 2 (G i)]
    {δ : ∀ i, HyperidealExpansion m 2 (G i)} {Q : ∀ i, Hyperideal m 2 (G i)}
    (hQ : IsTNAbsorbingDeltaSemiprimary (piExpansion δ) 2 (piHyperideal Q)) :
    (∃ u, IsTNAbsorbingDeltaSemiprimary (δ u) 2 (Q u) ∧ ∀ i, i ≠ u → δ i (Q i) = ⊤) ∨
    (∃ u v, u ≠ v ∧
      IsTNAbsorbingDeltaSemiprimary (δ u) 1 (Q u) ∧
      IsTNAbsorbingDeltaSemiprimary (δ v) 1 (Q v) ∧
      ∀ i, i ≠ u → i ≠ v → δ i (Q i) = ⊤) :=
  theorem_2_9_repaired hQ

/-- Upgrade of `Q₁ × G₂` from weakly $(t, n)$-absorbing to $(t, n)$-absorbing $\delta$-semiprimary
when `G₂` is nontrivial. -/
theorem theorem_2_37 {m n : ℕ} {G₁ G₂ : Type*}
    [CommKrasnerMNHyperring m n G₁] [CommKrasnerMNHyperring m n G₂] [Nontrivial G₂]
    {δ₁ : HyperidealExpansion m n G₁} {δ₂ : HyperidealExpansion m n G₂}
    {t : ℕ} {Q₁ : Hyperideal m n G₁}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary (prodExpansion δ₁ δ₂) t (prodHyperideal Q₁ ⊤)) :
    IsTNAbsorbingDeltaSemiprimary (prodExpansion δ₁ δ₂) t (prodHyperideal Q₁ ⊤) := by
  by_contra hnot
  have hzero := theorem_2_30 hQ hnot
  have hmem : ((0 : G₁), (1 : G₂)) ∈ prodHyperideal Q₁ (⊤ : Hyperideal m n G₂) :=
    ⟨Q₁.zero_mem, Hyperideal.mem_top 1⟩
  have hg : gIter (m := m) (n := n) t (fun _ ↦ ((0 : G₁), (1 : G₂))) ∈
      gIterSet (m := m) (n := n) t
        (fun _ ↦ (prodHyperideal Q₁ (⊤ : Hyperideal m n G₂) : Set (G₁ × G₂))) := by
    rw [mem_gIterSet]
    exact ⟨fun _ ↦ ((0 : G₁), (1 : G₂)), fun _ ↦ hmem, rfl⟩
  rw [hzero, Set.mem_singleton_iff, prod_gIter, Prod.ext_iff] at hg
  have h1 : gIter (m := m) (n := n) t (fun _ ↦ (1 : G₂)) = 1 := by
    rw [gIter_const, binPow_one_base]
  rw [h1] at hg
  exact one_ne_zero_of_nontrivial (m := m) (n := n) hg.2

/-- Repaired upgrade of weakly $(t, n)$-absorbing $\delta$-semiprimary product hyperideals on
`Fin (t * (n - 1) + 1)`: if each `G i` is nontrivial, each `δ i` satisfies `HasPropertyP`, and
`piHyperideal Q ≠ ⊥`, then `piHyperideal Q` is $(t, n)$-absorbing `(piExpansion δ)`-semiprimary. -/
theorem theorem_2_38_repaired {m n t : ℕ}
    {G : Fin (t * (n - 1) + 1) → Type*} [∀ i, CommKrasnerMNHyperring m n (G i)]
    [∀ i, Nontrivial (G i)]
    {δ : ∀ i, HyperidealExpansion m n (G i)} (hP : ∀ i, (δ i).HasPropertyP)
    {Q : ∀ i, Hyperideal m n (G i)} (hQ_ne_bot : piHyperideal Q ≠ ⊥)
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary (piExpansion δ) t (piHyperideal Q)) :
    IsTNAbsorbingDeltaSemiprimary (piExpansion δ) t (piHyperideal Q) := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G ⟨0, Nat.succ_pos _⟩)
  have ht : 1 ≤ t := hQ.1
  have hex_ne0 : ∃ a ∈ piHyperideal Q, a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQ_ne_bot
    refine le_antisymm (fun a ha ↦ ?_) bot_le
    rw [Hyperideal.mem_bot]
    exact hall a ha
  rcases hex_ne0 with ⟨a, haQ, ha0⟩
  let x : Fin (t * (n - 1) + 1) → ∀ j, G j :=
    fun i ↦ Function.update (1 : ∀ j, G j) i (a i)
  have hx_prod : finsetProd (m := m) (n := n) Finset.univ x = a := by
    funext j
    rw [Pi.finsetProd_apply,
      ← Finset.insert_erase (Finset.mem_univ j),
      finsetProd_insert (Finset.notMem_erase j _)]
    have hxj : x j j = a j := by simp [x]
    have hrest : finsetProd (m := m) (n := n) (Finset.univ.erase j) (fun i ↦ x i j) = 1 := by
      have hcongr : finsetProd (m := m) (n := n) (Finset.univ.erase j) (fun i ↦ x i j) =
          finsetProd (m := m) (n := n) (Finset.univ.erase j) (fun _ ↦ (1 : G j)) :=
        finsetProd_congr rfl fun i hi ↦ by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [x, hij.symm]
      rw [hcongr, finsetProd_const_one]
    rw [hxj, hrest, binMul_one]
  rcases (isWeaklyTNAbsorbingDeltaSemiprimary_iff_finsetProd.mp hQ).2.2 x
      (by rwa [hx_prod]) (by rwa [hx_prod]) with ⟨S, hcardS, hSx⟩
  rw [piExpansion_piHyperideal, mem_piHyperideal] at hSx
  have hlt_card : S.card < (Finset.univ : Finset (Fin (t * (n - 1) + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin, hcardS]
    have hmul : (t - 1) * (n - 1) + (n - 1) = t * (n - 1) := by
      conv_rhs => rw [show t = (t - 1) + 1 by omega, Nat.succ_mul]
    omega
  have hcompl_pos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    exact Nat.sub_pos_of_lt hlt_card
  rcases Finset.card_pos.mp hcompl_pos with ⟨j₀, hj₀_diff⟩
  have hj₀_not : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀_diff).2
  have hSj₀ : finsetProd (m := m) (n := n) S (fun i ↦ x i j₀) = 1 := by
    have hcongr : finsetProd (m := m) (n := n) S (fun i ↦ x i j₀) =
        finsetProd (m := m) (n := n) S (fun _ ↦ (1 : G j₀)) :=
      finsetProd_congr rfl fun i hi ↦ by
        have hij : j₀ ≠ i := fun h ↦ hj₀_not (h ▸ hi)
        simp [x, hij]
    rw [hcongr, finsetProd_const_one]
  have h1_mem : (1 : G j₀) ∈ δ j₀ (Q j₀) := by
    have hj := hSx j₀
    rwa [Pi.finsetProd_apply, hSj₀] at hj
  have hQj₀_top : Q j₀ = ⊤ :=
    (hP j₀ (Q j₀)).mp (Hyperideal.eq_top_iff_one_mem.mpr h1_mem)
  by_contra hnot
  have hzero := theorem_2_30 hQ hnot
  let y : ∀ j, G j := Function.update (0 : ∀ j, G j) j₀ 1
  have hy_mem : y ∈ piHyperideal Q := by
    rw [mem_piHyperideal]
    intro j
    by_cases hjj₀ : j = j₀
    · subst hjj₀; simp [y, hQj₀_top]
    · simp [y, hjj₀, (Q j).zero_mem]
  have hg : gIter (m := m) (n := n) t (fun _ ↦ y) ∈
      gIterSet (m := m) (n := n) t (fun _ ↦ (piHyperideal Q : Set (∀ j, G j))) :=
    mem_gIterSet.mpr ⟨fun _ ↦ y, fun _ ↦ hy_mem, rfl⟩
  rw [hzero, Set.mem_singleton_iff] at hg
  have hgj₀ := congrFun hg j₀
  rw [Pi.gIter_apply] at hgj₀
  simp only [y, Function.update_self, gIter_const, binPow_one_base] at hgj₀
  exact one_ne_zero_of_nontrivial (m := m) (n := n) (G := G j₀) hgj₀

/-- Repaired weak product decomposition on three factors (`(t + 1) * (2 - 1) + 1 = 3` at
`t = 1, n = 2`): if each `G i` is nontrivial, each `δ i` satisfies `HasPropertyP`,
`piHyperideal Q ≠ ⊥`, and `piHyperideal Q` is weakly $(2, 2)$-absorbing `(piExpansion δ)`-
semiprimary, then either one `Q u` is $(2, 2)$-absorbing `δ u`-semiprimary and the other two are
`⊤`, or two `Q u, Q v` are $(1, 2)$-absorbing `δ u, δ v`-semiprimary and the third is `⊤`. -/
theorem theorem_2_39_repaired {m : ℕ}
    {G : Fin (2 * (2 - 1) + 1) → Type*} [∀ i, CommKrasnerMNHyperring m 2 (G i)]
    [∀ i, Nontrivial (G i)]
    {δ : ∀ i, HyperidealExpansion m 2 (G i)} (hP : ∀ i, (δ i).HasPropertyP)
    {Q : ∀ i, Hyperideal m 2 (G i)} (hQ_ne_bot : piHyperideal Q ≠ ⊥)
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary (piExpansion δ) 2 (piHyperideal Q)) :
    (∃ u, IsTNAbsorbingDeltaSemiprimary (δ u) 2 (Q u) ∧ ∀ i, i ≠ u → Q i = ⊤) ∨
    (∃ u v, u ≠ v ∧
      IsTNAbsorbingDeltaSemiprimary (δ u) 1 (Q u) ∧
      IsTNAbsorbingDeltaSemiprimary (δ v) 1 (Q v) ∧
      ∀ i, i ≠ u → i ≠ v → Q i = ⊤) := by
  have hstrong := theorem_2_38_repaired hP hQ_ne_bot hQ
  rcases theorem_2_9_repaired hstrong with ⟨u, hu, htop⟩ | ⟨u, v, huv, hu, hv, htop⟩
  · exact Or.inl ⟨u, hu, fun i hiu ↦ (hP i (Q i)).mp (htop i hiu)⟩
  · exact Or.inr ⟨u, v, huv, hu, hv, fun i hiu hiv ↦ (hP i (Q i)).mp (htop i hiu hiv)⟩

/-- Repaired two-factor weak product decomposition at `t = 1, n = 2` under nonvanishing cube
`gIterSet 2 (Q₁ × Q₂) ≠ {(0, 0)}`. -/
theorem theorem_2_39_repaired_two_factors {m : ℕ} {G₁ G₂ : Type*}
    [CommKrasnerMNHyperring m 2 G₁] [CommKrasnerMNHyperring m 2 G₂]
    {δ₁ : HyperidealExpansion m 2 G₁} {δ₂ : HyperidealExpansion m 2 G₂}
    (hP₁ : δ₁.HasPropertyP) (hP₂ : δ₂.HasPropertyP)
    {Q₁ : Hyperideal m 2 G₁} {Q₂ : Hyperideal m 2 G₂}
    (hcube : gIterSet (m := m) (n := 2) 2
      (fun _ ↦ (prodHyperideal Q₁ Q₂ : Set (G₁ × G₂))) ≠ {(0 : G₁ × G₂)})
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary (prodExpansion δ₁ δ₂) 2 (prodHyperideal Q₁ Q₂)) :
    (IsTNAbsorbingDeltaSemiprimary δ₁ 2 Q₁ ∧ Q₂ = ⊤) ∨
    (IsTNAbsorbingDeltaSemiprimary δ₂ 2 Q₂ ∧ Q₁ = ⊤) ∨
    (IsTNAbsorbingDeltaSemiprimary δ₁ 1 Q₁ ∧ IsTNAbsorbingDeltaSemiprimary δ₂ 1 Q₂) := by
  have hstrong : IsTNAbsorbingDeltaSemiprimary (prodExpansion δ₁ δ₂) 2 (prodHyperideal Q₁ Q₂) := by
    by_contra hnot
    exact hcube (theorem_2_30 hQ hnot)
  rcases theorem_2_8_repaired (t := 1) le_rfl hstrong with ⟨h1, htop2⟩ | ⟨h2, htop1⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, (hP₂ Q₂).mp htop2⟩
  · exact Or.inr (Or.inl ⟨h2, (hP₁ Q₁).mp htop1⟩)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

end ProductAbsorption

end Papers.arxiv_2304_13526
