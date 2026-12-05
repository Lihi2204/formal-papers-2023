module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Gray, J. Robert Johnson, "Asymmetry of
   2-step transit probabilities in 2-coloured regular graphs", arXiv:2307.06054,
   https://arxiv.org/abs/2307.06054, DOI: https://doi.org/10.1016/j.disc.2025.114645. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06054.GeneralBound
public import Papers.arxiv_2307_06054.TorusConvexity
public import Papers.arxiv_2307_06054.LatticeCovers

/-!
# Torus Constructed Region, Extreme-Point Exclusion, and Full Bound Attainment

Sandwich bounds $X_{2m} \subseteq \mathcal{P}(\mathcal{T}^m) \subseteq D_{2m}$ for discrete
tori from integer-lattice independent exact covers, local pigeonhole exclusion of the parabolic
extreme points $(\ell / (2m), (\ell / (2m))^2)$ ($1 \le \ell < m$) from
$\mathcal{P}(\mathcal{T}^m)$, attainment $\mathcal{P}((k \cdot G)) = D_d$ for disjoint copies of
any finite $d$-regular graph possessing independent exact $r$-covers for all $0 \le r \le d$,
unconditional specialization $\mathcal{P}((k \cdot \mathrm{cubicCoverGraph})) = D_3$, and
single-copy rigidity on `cubicCoverGraph`, proved under standard Lean axioms.

## Main declarations

* **Torus constructed region and sandwich bounds**: `torusConstructedRegion`,
  `convex_torusConstructedRegion`, `isCompact_torusConstructedRegion`,
  `isClosed_torusConstructedRegion`, `swap_mem_torusConstructedRegion_iff`,
  `torusConstructedRegion_eq`, `torusConstructedRegion_subset_asymptoticTransitSet`,
  `asymptoticTransitSet_torusSeq_subset_transitBoundRegion`,
  `torusConstructedRegion_subset_and_subset_transitBoundRegion`.
* **Exclusion of lower extreme points on discrete tori**: `one_le_torusGraph_extreme_defect`,
  `not_mem_asymptoticTransitSet_torusSeq_of_lt`,
  `swap_not_mem_asymptoticTransitSet_torusSeq_of_lt`.
* **Full $D_d$ attainment from finite exact covers and `cubicCoverGraph`**:
  `exactCoverCopiesRed`, `stayProbPair_exactCoverCopiesRed`,
  `exists_stayProbPair_disjointCopies_of_isIndepExactCover`,
  `asymptoticTransitSet_disjointCopies_eq_transitBoundRegion`,
  `asymptoticTransitSet_disjointCopies_cubicCoverGraph`,
  `not_exists_isBalancedColoring_cubicCoverGraph_one_third`.

## Source correspondence

Corresponds to `asymmetry.tex` (`arXiv:2307.06054`):
* Section 5, `\label{construction}` (lines 376--385): `torusConstructedRegion`,
  `torusConstructedRegion_eq`, `torusConstructedRegion_subset_asymptoticTransitSet`,
  `asymptoticTransitSet_torusSeq_subset_transitBoundRegion`,
  `torusConstructedRegion_subset_and_subset_transitBoundRegion`.
* Section 5 (line 515): `one_le_torusGraph_extreme_defect`,
  `not_mem_asymptoticTransitSet_torusSeq_of_lt`,
  `swap_not_mem_asymptoticTransitSet_torusSeq_of_lt`.
* Section 6 (lines 545--568): `exactCoverCopiesRed`, `stayProbPair_exactCoverCopiesRed`,
  `asymptoticTransitSet_disjointCopies_eq_transitBoundRegion`,
  `asymptoticTransitSet_disjointCopies_cubicCoverGraph`,
  `not_exists_isBalancedColoring_cubicCoverGraph_one_third`.

## Formalization Notes

* Line 545 remarks that if a finite $d$-regular graph $G$ contains an independent exact $r$-cover
  for every $0 \le r \le d$, then "this graph has colourings with $P_2(R, B)$ achieving each of
  the extreme points of $D_d$". When $G$ is connected (as holds for `cubicCoverGraph` on lines
  547--568), a single copy admits no balanced colouring achieving any positive extreme point
  $(\ell / d, (\ell / d)^2)$ (`not_exists_isBalancedColoring_cubicCoverGraph_one_third`, via
  `stayProbPair_ne_extreme_of_connected`); instead, `disjointCopies (2 * d) G` achieves every
  extreme point exactly (`stayProbPair_exactCoverCopiesRed`), so $\mathcal{P}((k \cdot G)) = D_d$
  holds unchanged (`asymptoticTransitSet_disjointCopies_eq_transitBoundRegion`).
-/

public section

namespace Papers.arxiv_2307_06054

open SimpleGraph Combinatorics.Grid
open scoped Finset BigOperators

/-! ### 1. Torus Constructed Region $X_{2m}$ and Sandwich Bounds -/

section TorusConstructedRegion

/-- The symmetric convex hull
$X_{2m} = \mathrm{SymConv}\{(\ell / (2m), (\ell / (2m))^2) :
\ell \in \{0, m, 2m - 2, 2m - 1, 2m\}\}$ of torus extreme points constructed from modular
integer-lattice exact covers. -/
noncomputable def torusConstructedRegion (m : ℕ) : Set (ℝ × ℝ) :=
  symConvexHull ((fun l : ℕ ↦ ((l : ℝ) / (2 * m), ((l : ℝ) / (2 * m)) ^ 2)) ''
    ({0, m, 2 * m - 2, 2 * m - 1, 2 * m} : Set ℕ))

lemma torusConstructedRegion_def (m : ℕ) : torusConstructedRegion m =
    symConvexHull ((fun l : ℕ ↦ ((l : ℝ) / (2 * m), ((l : ℝ) / (2 * m)) ^ 2)) ''
      ({0, m, 2 * m - 2, 2 * m - 1, 2 * m} : Set ℕ)) := by rfl

/-- `torusConstructedRegion m` is convex in $\mathbb{R}^2$. -/
theorem convex_torusConstructedRegion (m : ℕ) : Convex ℝ (torusConstructedRegion m) := by
  rw [torusConstructedRegion_def]; exact convex_symConvexHull _

/-- `torusConstructedRegion m` is compact in $\mathbb{R}^2$. -/
theorem isCompact_torusConstructedRegion (m : ℕ) : IsCompact (torusConstructedRegion m) := by
  rw [torusConstructedRegion_def]; exact isCompact_symConvexHull (Set.Finite.image _ (by simp))

/-- `torusConstructedRegion m` is closed in $\mathbb{R}^2$. -/
theorem isClosed_torusConstructedRegion (m : ℕ) : IsClosed (torusConstructedRegion m) :=
  (isCompact_torusConstructedRegion m).isClosed

lemma swap_mem_torusConstructedRegion {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ torusConstructedRegion m) :
    p.swap ∈ torusConstructedRegion m := by
  rw [torusConstructedRegion_def] at hp ⊢; exact swap_mem_symConvexHull hp

@[simp] lemma swap_mem_torusConstructedRegion_iff {m : ℕ} {p : ℝ × ℝ} :
    p.swap ∈ torusConstructedRegion m ↔ p ∈ torusConstructedRegion m :=
  ⟨fun h ↦ by simpa using swap_mem_torusConstructedRegion h, swap_mem_torusConstructedRegion⟩

/-- Explicit five-generator representation of `torusConstructedRegion m` for `2 ≤ m`. -/
theorem torusConstructedRegion_eq {m : ℕ} (hm : 2 ≤ m) :
    torusConstructedRegion m = symConvexHull {(0, 0), (1 / 2, 1 / 4),
      ((2 * (m : ℝ) - 2) / (2 * m), ((2 * (m : ℝ) - 2) / (2 * m)) ^ 2),
      ((2 * (m : ℝ) - 1) / (2 * m), ((2 * (m : ℝ) - 1) / (2 * m)) ^ 2), (1, 1)} := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_half : (m : ℝ) / (2 * (m : ℝ)) = 1 / 2 := by field_simp
  have h2m_one : ((2 * m : ℕ) : ℝ) / (2 * (m : ℝ)) = 1 := by
    push_cast; exact div_self (mul_ne_zero two_ne_zero hm_ne)
  have hsub2 : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hsub1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [torusConstructedRegion_def]; congr 1; ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨l, rfl | rfl | rfl | rfl | rfl, rfl⟩
    exacts [Or.inl (by norm_num), Or.inr (Or.inl (by rw [hm_half]; norm_num)),
      Or.inr (Or.inr (Or.inl (by rw [hsub2]))),
      Or.inr (Or.inr (Or.inr (Or.inl (by rw [hsub1])))),
      Or.inr (Or.inr (Or.inr (Or.inr (by rw [h2m_one]; norm_num))))]
  · rcases h with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, Or.inl rfl, by norm_num⟩, ⟨m, Or.inr (Or.inl rfl), by rw [hm_half]; norm_num⟩,
      ⟨2 * m - 2, Or.inr (Or.inr (Or.inl rfl)), by rw [hsub2]⟩,
      ⟨2 * m - 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hsub1]⟩,
      ⟨2 * m, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [h2m_one]; norm_num⟩]

/-- For `2 ≤ m`, `torusConstructedRegion m` is contained in the torus $2$-step asymptotic transit
set `asymptoticTransitSet (torusSeq m)`. -/
theorem torusConstructedRegion_subset_asymptoticTransitSet {m : ℕ} (hm : 2 ≤ m) :
    torusConstructedRegion m ⊆ asymptoticTransitSet (torusSeq m) := by
  have hcov_mem : ∀ r : ℕ, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = m ∨ r = 2 * m) →
      ((2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ)),
        ((2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ))) ^ 2) ∈
        asymptoticTransitSet (torusSeq m) := fun r hr ↦
    swap_mem_asymptoticTransitSet (mem_asymptoticTransitSet_torusSeq_of_isIndepExactCover hm
      (exists_isIndepExactCover_intLatticeGraph hm hr))
  have hgen : ∀ l : ℕ, l ∈ ({0, m, 2 * m - 2, 2 * m - 1, 2 * m} : Set ℕ) →
      ((l : ℝ) / (2 * m), ((l : ℝ) / (2 * m)) ^ 2) ∈ asymptoticTransitSet (torusSeq m) := by
    rintro l (rfl | hlm | rfl | rfl | h2m)
    · simpa using hcov_mem (2 * m) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rw [hlm]; convert hcov_mem m (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) using 2 <;> ring
    · rw [show ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - (2 : ℕ) by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl]
      exact hcov_mem 2 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [show ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - (1 : ℕ) by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl]
      exact hcov_mem 1 (Or.inr (Or.inl rfl))
    · rw [h2m]; convert hcov_mem 0 (Or.inl rfl) using 2 <;> push_cast <;> ring
  rw [torusConstructedRegion_def]
  refine symConvexHull_minimal (convex_asymptoticTransitSet_torusSeq m) ?_ ?_
  · rintro _ ⟨l, hl, rfl⟩; exact hgen l hl
  · rintro _ ⟨l, hl, rfl⟩; exact swap_mem_asymptoticTransitSet (hgen l hl)

/-- For every dimension `m : ℕ`, the torus $2$-step asymptotic transit set
`asymptoticTransitSet (torusSeq m)` is contained in `transitBoundRegion (2 * m)`. -/
theorem asymptoticTransitSet_torusSeq_subset_transitBoundRegion (m : ℕ) :
    asymptoticTransitSet (torusSeq m) ⊆ transitBoundRegion (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [asymptoticTransitSet_def, asymptoticStepTransitSet_torusSeq_zero]
    exact Set.empty_subset _
  · refine asymptoticTransitSet_subset_of_forall (isClosed_transitBoundRegion (2 * m))
      fun k R B hbal ↦ ?_
    have _ : Nonempty (Fin m → Fin k) := ⟨fun _ ↦ ⟨0, k.pos⟩⟩
    rcases lt_trichotomy (k : ℕ) 2 with hk1 | hk2 | hk3
    · have hk_eq : (k : ℕ) = 1 := by have := k.pos; omega
      have hcard : Fintype.card (Fin m → Fin k) = 1 := by simp [hk_eq]
      obtain ⟨_, _⟩ := hbal.even_card; omega
    · obtain rfl : k = 2 := Subtype.ext hk2
      exact transitBoundRegion_subset_mul_left (c := 2) (by decide)
        (stayProbPair_mem_transitBoundRegion hm (isRegularOfDegree_torusGraph_two m) hbal)
    · exact stayProbPair_mem_transitBoundRegion (by omega)
        (isRegularOfDegree_torusGraph (by omega)) hbal

/-- Combined sandwich inclusion
`torusConstructedRegion m ⊆ asymptoticTransitSet (torusSeq m) ⊆ transitBoundRegion (2 * m)`
for `2 ≤ m`. -/
theorem torusConstructedRegion_subset_and_subset_transitBoundRegion {m : ℕ} (hm : 2 ≤ m) :
    torusConstructedRegion m ⊆ asymptoticTransitSet (torusSeq m) ∧
      asymptoticTransitSet (torusSeq m) ⊆ transitBoundRegion (2 * m) :=
  ⟨torusConstructedRegion_subset_asymptoticTransitSet hm,
    asymptoticTransitSet_torusSeq_subset_transitBoundRegion m⟩

end TorusConstructedRegion

/-! ### 2. Exclusion of Extreme Points $(\ell / (2m), (\ell / (2m))^2)$ for $1 \le \ell < m$ -/

section ExtremePointExclusion

private lemma sub_one_ne_add_one_fin {k : ℕ} [NeZero k] (hk : 3 ≤ k) (a : Fin k) :
    a - 1 ≠ a + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩; intro h
  have h1 := congrArg (· + 1) h; rw [sub_add_cancel, add_assoc] at h1
  have hval := congrArg Fin.val (show (1 + 1 : Fin (n + 3)) = 0 by
    simpa [add_sub_cancel_left] using (congrArg (fun x ↦ x - a) h1).symm)
  change 2 % (n + 3) = 0 at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

private def torusUnitStep {m k : ℕ} [NeZero k] (p : Fin m × Bool) (z : Fin m → Fin k) :
    Fin m → Fin k :=
  Function.update z p.1 (if p.2 then z p.1 + 1 else z p.1 - 1)

private lemma mem_neighborFinset_cycleGraph_step {k : ℕ} [NeZero k] (hk : 3 ≤ k) (a : Fin k)
    (b : Bool) : (if b then a + 1 else a - 1) ∈ (cycleGraph k).neighborFinset a := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  rw [cycleGraph_neighborFinset]; cases b <;> simp

private lemma torusGraph_adj_torusUnitStep {m k : ℕ} [NeZero k] (hk : 3 ≤ k) (p : Fin m × Bool)
    (z : Fin m → Fin k) : (torusGraph m k).Adj z (torusUnitStep p z) := by
  rw [torusGraph_adj]; refine ⟨p.1, ?_, fun j hj ↦ by simp [torusUnitStep, hj]⟩
  simpa [torusUnitStep] using
    (mem_neighborFinset _ _ _).mp (mem_neighborFinset_cycleGraph_step hk (z p.1) p.2)

private lemma torusUnitStep_injective {m k : ℕ} [NeZero k] (hk : 3 ≤ k) (z : Fin m → Fin k) :
    Function.Injective fun p : Fin m × Bool ↦ torusUnitStep p z := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hv := congrFun h i₁
  by_cases hi : i₁ = i₂
  · subst hi; simp only [torusUnitStep, Function.update_self] at hv
    cases b₁ <;> cases b₂ <;> [rfl; exact (sub_one_ne_add_one_fin hk (z i₁) hv).elim;
      exact (sub_one_ne_add_one_fin hk (z i₁) hv.symm).elim; rfl]
  · simp only [torusUnitStep, Function.update_self, Function.update_of_ne hi] at hv
    exact (((mem_neighborFinset _ _ _).mp
      (mem_neighborFinset_cycleGraph_step hk (z i₁) b₁)).ne hv.symm).elim

private lemma image_torusUnitStep_eq_neighborFinset {m k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (z : Fin m → Fin k) : Finset.univ.image (fun p : Fin m × Bool ↦ torusUnitStep p z) =
      (torusGraph m k).neighborFinset z := by
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
    exact (mem_neighborFinset _ _ _).mpr (torusGraph_adj_torusUnitStep hk p z)
  · rw [Finset.card_image_of_injective _ (torusUnitStep_injective hk z),
      card_neighborFinset_eq_degree, (isRegularOfDegree_torusGraph hk).degree_eq z,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

private lemma torusUnitStep_adj_of_perp {m k : ℕ} [NeZero k] {x y : Fin m → Fin k} {i : Fin m}
    (hadj_i : (cycleGraph k).Adj (y i) (x i)) (heq : ∀ j ≠ i, y j = x j)
    {p : Fin m × Bool} (hp : p.1 ≠ i) :
    (torusGraph m k).Adj (torusUnitStep p y) (torusUnitStep p x) := by
  rw [torusGraph_adj]; refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · simp [torusUnitStep, Function.update_of_ne hp.symm, hadj_i]
  · by_cases hjp : j = p.1
    · rw [hjp]; simp [torusUnitStep, heq p.1 hp]
    · simp [torusUnitStep, Function.update_of_ne hjp, heq j hj]

private lemma le_card_perp_steps_in_red {m k l : ℕ} [NeZero k] (hk : 3 ≤ k)
    {R B : Finset (Fin m → Fin k)} (hbal : IsBalancedColoring R B) {z w : Fin m → Fin k}
    (hz : z ∈ degreeClass (torusGraph m k) B l) (hwB : w ∈ B) {i : Fin m}
    (hadj_i : (cycleGraph k).Adj (z i) (w i)) (heq : ∀ j ≠ i, z j = w j) :
    2 * m - l - 1 ≤ #(((Finset.univ.erase i) ×ˢ (Finset.univ : Finset Bool)).filter
      fun p ↦ torusUnitStep p z ∈ R) := by
  have hreg := isRegularOfDegree_torusGraph (m := m) hk
  have hzB_deg := (mem_degreeClass.mp hz).2
  have hzR_deg : inducedDegree (torusGraph m k) R z = 2 * m - l := by
    have := inducedDegree_add_of_isBalancedColoring hreg hbal z; omega
  have htot : #(Finset.univ.filter fun p : Fin m × Bool ↦ torusUnitStep p z ∈ R) = 2 * m - l := by
    rw [← hzR_deg, inducedDegree_eq_card_neighborFinset_filter,
      ← image_torusUnitStep_eq_neighborFinset hk z, Finset.filter_image,
      Finset.card_image_of_injective _ (torusUnitStep_injective hk z)]
  have hw_nb : w ∈ Finset.univ.image (fun p : Fin m × Bool ↦ torusUnitStep p z) := by
    rw [image_torusUnitStep_eq_neighborFinset hk z]
    exact (mem_neighborFinset _ _ _).mpr (torusGraph_adj.mpr ⟨i, hadj_i, heq⟩)
  obtain ⟨p₀, _, hp₀_eq⟩ := Finset.mem_image.mp hw_nb
  have hp₀_fst : p₀.1 = i := by
    by_contra hne
    have hval := heq p₀.1 hne; rw [← hp₀_eq, torusUnitStep, Function.update_self] at hval
    exact ((mem_neighborFinset _ _ _).mp
      (mem_neighborFinset_cycleGraph_step hk (z p₀.1) p₀.2)).ne hval
  set perp := (Finset.univ.erase i) ×ˢ (Finset.univ : Finset Bool)
  set fib_i := ({i} : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)
  have hunion : perp ∪ fib_i = Finset.univ := by
    ext ⟨j, b⟩; simp only [perp, fib_i, Finset.mem_union, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, Finset.mem_singleton, and_true]; tauto
  have hp₀_fib : p₀ ∈ fib_i :=
    Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp₀_fst, Finset.mem_univ _⟩
  have hp₀_notR : torusUnitStep p₀ z ∉ R := hp₀_eq ▸ hbal.not_mem_of_mem_right hwB
  have hfib_le : #(fib_i.filter fun p ↦ torusUnitStep p z ∈ R) ≤ 1 := by
    have hsub : (fib_i.filter fun p ↦ torusUnitStep p z ∈ R) ⊆ fib_i.erase p₀ := fun p hp ↦
      let ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      Finset.mem_erase.mpr ⟨fun h ↦ hp₀_notR (h ▸ hp2), hp1⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hp₀_fib, show #fib_i = 2 by simp [fib_i]] at hcard
  have hsplit : #(Finset.univ.filter fun p : Fin m × Bool ↦ torusUnitStep p z ∈ R) ≤
      #(perp.filter fun p ↦ torusUnitStep p z ∈ R) +
        #(fib_i.filter fun p ↦ torusUnitStep p z ∈ R) := by
    rw [← hunion, Finset.filter_union]; exact Finset.card_union_le _ _
  omega

private lemma exists_red_interior_adj_of_adj_degreeClass {m k l : ℕ} (hk : 3 ≤ k) (hl1 : 1 ≤ l)
    (hlm : l < m) {R B : Finset (Fin m → Fin k)} (hbal : IsBalancedColoring R B)
    {y x : Fin m → Fin k} (hy : y ∈ degreeClass (torusGraph m k) B l)
    (hx : x ∈ degreeClass (torusGraph m k) B l) (hadj : (torusGraph m k).Adj y x) :
    ∃ u ∈ R.filter (fun u ↦ 0 < inducedDegree (torusGraph m k) R u ∧
      inducedDegree (torusGraph m k) R u < 2 * m), (torusGraph m k).Adj u x := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨i, hadj_i, heq⟩ := torusGraph_adj.mp hadj
  set perp := (Finset.univ.erase i) ×ˢ (Finset.univ : Finset Bool)
  set X_p := perp.filter fun p ↦ torusUnitStep p x ∈ R
  set Y_p := perp.filter fun p ↦ torusUnitStep p y ∈ R
  have hX : 2 * m - l - 1 ≤ #X_p := le_card_perp_steps_in_red hk hbal hx
    (mem_degreeClass.mp hy).1 hadj_i.symm fun j hj ↦ (heq j hj).symm
  have hY : 2 * m - l - 1 ≤ #Y_p := le_card_perp_steps_in_red hk hbal hy
    (mem_degreeClass.mp hx).1 hadj_i heq
  have hperp_card : #perp = 2 * m - 2 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Finset.card_univ, Fintype.card_bool]; omega
  have hunion_le : #(X_p ∪ Y_p) ≤ 2 * m - 2 := hperp_card ▸ Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter_sum := Finset.card_union_add_card_inter X_p Y_p
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < #(X_p ∩ Y_p) by omega)
  obtain ⟨hpX, hpY⟩ := Finset.mem_inter.mp hp
  have hp_ne : p.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp hpX).1).1).1
  have hadj_ux := (torusGraph_adj_torusUnitStep hk p x).symm
  have hadj_uv := (torusUnitStep_adj_of_perp hadj_i heq hp_ne).symm
  have hposR : 0 < inducedDegree (torusGraph m k) R (torusUnitStep p x) :=
    pos_inducedDegree_iff.mpr ⟨torusUnitStep p y, (Finset.mem_filter.mp hpY).2, hadj_uv⟩
  have hposB : 0 < inducedDegree (torusGraph m k) B (torusUnitStep p x) :=
    pos_inducedDegree_iff.mpr ⟨x, (mem_degreeClass.mp hx).1, hadj_ux⟩
  have hsum := inducedDegree_add_of_isBalancedColoring (isRegularOfDegree_torusGraph hk) hbal
    (torusUnitStep p x)
  exact ⟨torusUnitStep p x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpX).2, hposR, by omega⟩,
    hadj_ux⟩

private lemma card_red_interior_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 0 < d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) {S : Finset V}
    (hS : S.Nonempty) :
    (#(S.filter fun u ↦ 0 < inducedDegree G S u ∧ inducedDegree G S u < d) : ℝ) ≤
      (#S : ℝ) * (d : ℝ) ^ 2 * (normalizedInternalDegree G d S - stayProb G 2 S) := by
  let S_int := S.filter fun u ↦ 0 < inducedDegree G S u ∧ inducedDegree G S u < d
  have hnonneg : ∀ u ∈ S, 0 ≤ (inducedDegree G S u : ℝ) * ((d : ℝ) - inducedDegree G S u) :=
    fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (by
      have hle : (inducedDegree G S u : ℝ) ≤ d := by
        exact_mod_cast inducedDegree_le_of_isRegularOfDegree hreg S u
      linarith)
  have hone : ∀ u ∈ S_int, (1 : ℝ) ≤
      (inducedDegree G S u : ℝ) * ((d : ℝ) - inducedDegree G S u) := fun u hu ↦ by
    obtain ⟨_, hpos, hlt⟩ := Finset.mem_filter.mp hu
    have h1 : 1 ≤ inducedDegree G S u * (d - inducedDegree G S u) := Nat.mul_pos hpos (by omega)
    rw [← Nat.cast_sub hlt.le, ← Nat.cast_mul]; exact_mod_cast h1
  calc (#S_int : ℝ) = ∑ _u ∈ S_int, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ S_int, (inducedDegree G S u : ℝ) * ((d : ℝ) - inducedDegree G S u) :=
          Finset.sum_le_sum hone
    _ ≤ ∑ u ∈ S, (inducedDegree G S u : ℝ) * ((d : ℝ) - inducedDegree G S u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u hu _ ↦ hnonneg u hu
    _ = (#S : ℝ) * (d : ℝ) ^ 2 * (normalizedInternalDegree G d S - stayProb G 2 S) :=
          sum_inducedDegree_mul_sub hd hreg hS

private lemma card_degree_ne_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 0 < d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) {S : Finset V}
    (hS : S.Nonempty) (l : ℕ) :
    (#(S.filter fun v ↦ inducedDegree G S v ≠ l) : ℝ) ≤
      (#S : ℝ) * ((d : ℝ) ^ 2 * (stayProb G 2 S - normalizedInternalDegree G d S ^ 2) +
        ((d : ℝ) * normalizedInternalDegree G d S - (l : ℝ)) ^ 2) := by
  let S_bad := S.filter fun v ↦ inducedDegree G S v ≠ l
  have hone : ∀ v ∈ S_bad, (1 : ℝ) ≤ ((inducedDegree G S v : ℝ) - (l : ℝ)) ^ 2 := fun v hv ↦ by
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp hv).2 with hlt | hgt
    · have hle : (inducedDegree G S v : ℝ) + 1 ≤ l := by exact_mod_cast hlt
      nlinarith
    · have hle : (l : ℝ) + 1 ≤ inducedDegree G S v := by exact_mod_cast hgt
      nlinarith
  have hsq : (#S : ℝ) * (d : ℝ) ^ 2 * stayProb G 2 S =
      ∑ v ∈ S, (inducedDegree G S v : ℝ) ^ 2 := by
    rw [stayProb_two_eq_sum_sq_div hreg hd hS, mul_div_cancel₀ _ (mul_ne_zero
      (Nat.cast_ne_zero.mpr hS.card_pos.ne') (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd.ne')))]
  have hlin : ∑ v ∈ S, (inducedDegree G S v : ℝ) =
      (#S : ℝ) * (d : ℝ) * normalizedInternalDegree G d S := by
    rw [mul_normalizedInternalDegree hd hS, internalDegreeSum_def]; push_cast; rfl
  have hexp : ∑ v ∈ S, ((inducedDegree G S v : ℝ) - (l : ℝ)) ^ 2 =
      ((∑ v ∈ S, (inducedDegree G S v : ℝ) ^ 2) -
        2 * (l : ℝ) * ∑ v ∈ S, (inducedDegree G S v : ℝ)) + (#S : ℝ) * (l : ℝ) ^ 2 := by
    simp_rw [show ∀ v : V, ((inducedDegree G S v : ℝ) - (l : ℝ)) ^ 2 =
      ((inducedDegree G S v : ℝ) ^ 2 - 2 * (l : ℝ) * (inducedDegree G S v : ℝ)) + (l : ℝ) ^ 2
      from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  calc (#S_bad : ℝ) = ∑ _v ∈ S_bad, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ S_bad, ((inducedDegree G S v : ℝ) - (l : ℝ)) ^ 2 := Finset.sum_le_sum hone
    _ ≤ ∑ v ∈ S, ((inducedDegree G S v : ℝ) - (l : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ = (#S : ℝ) * ((d : ℝ) ^ 2 * (stayProb G 2 S - normalizedInternalDegree G d S ^ 2) +
          ((d : ℝ) * normalizedInternalDegree G d S - (l : ℝ)) ^ 2) := by
          rw [hexp, ← hsq, hlin]; ring

private lemma card_adj_pairs_le_mul {V : Type*} [Fintype V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) (X Y : Finset V) :
    #((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2) ≤ d * #Y := by
  classical
  have hsub : ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2) ⊆
      Y.biUnion fun x ↦ (G.neighborFinset x).image fun y ↦ (y, x) := by
    rintro ⟨y, x⟩ hp
    obtain ⟨hp_prod, hadj⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨x, (Finset.mem_product.mp hp_prod).2, Finset.mem_image.mpr
      ⟨y, (mem_neighborFinset _ _ _).mpr hadj.symm, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun x _ ↦ Finset.card_image_le.trans_eq
    ((G.card_neighborFinset_eq_degree x).trans (hreg.degree_eq x))).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Quantitative extreme-point defect inequality on `torusGraph m k`: for `3 ≤ k`, `1 ≤ l < m`,
and any balanced $2$-colouring `(R, B)` of `torusGraph m k`, the defects `α - P_2(R)`,
`P_2(B) - α^2`, and `(2m α - l)^2` (`α = normalizedInternalDegree (torusGraph m k) (2 * m) R`)
satisfy a uniform positive lower bound independent of `k`. -/
theorem one_le_torusGraph_extreme_defect {m k l : ℕ} (hk : 3 ≤ k) (hl1 : 1 ≤ l) (hlm : l < m)
    {R B : Finset (Fin m → Fin k)} (hbal : IsBalancedColoring R B) :
    (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ 4 *
        (normalizedInternalDegree (torusGraph m k) (2 * m) R - stayProb (torusGraph m k) 2 R) +
      (((2 * m : ℕ) : ℝ) + l) * (((2 * m : ℕ) : ℝ) ^ 2 *
        (stayProb (torusGraph m k) 2 B -
          normalizedInternalDegree (torusGraph m k) (2 * m) R ^ 2) +
        (((2 * m : ℕ) : ℝ) * normalizedInternalDegree (torusGraph m k) (2 * m) R -
          (l : ℝ)) ^ 2) := by
  set d : ℕ := 2 * m
  set α : ℝ := normalizedInternalDegree (torusGraph m k) d R
  have hd : 0 < d := by omega
  have hreg : (torusGraph m k).IsRegularOfDegree d := isRegularOfDegree_torusGraph hk
  have _ : Nonempty (Fin m → Fin k) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  set R_int := R.filter fun u ↦ 0 < inducedDegree (torusGraph m k) R u ∧
    inducedDegree (torusGraph m k) R u < d
  set B_l := degreeClass (torusGraph m k) B l
  set B_bad := B.filter fun v ↦ inducedDegree (torusGraph m k) B v ≠ l
  have hB_part : #B_l + #B_bad = #B := by
    have hdisj : Disjoint B_l B_bad := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (mem_degreeClass.mp h1).2
    have hunion : B_l ∪ B_bad = B := by
      ext v; simp only [B_l, B_bad, Finset.mem_union, mem_degreeClass, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let P_all := (B_l ×ˢ B).filter fun p ↦ (torusGraph m k).Adj p.1 p.2
  let P_good := (B_l ×ˢ B_l).filter fun p ↦ (torusGraph m k).Adj p.1 p.2
  let P_bad := (B_l ×ˢ B_bad).filter fun p ↦ (torusGraph m k).Adj p.1 p.2
  have hP_all_card : #P_all = l * #B_l := by
    have hbi : P_all = B_l.biUnion fun y ↦
        (B.filter ((torusGraph m k).Adj y)).image fun x ↦ (y, x) := by
      ext ⟨y, x⟩
      simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hy, hx⟩, hadj⟩ ↦ ⟨y, hy, x, ⟨hx, hadj⟩, rfl, rfl⟩,
        fun ⟨_, hy, _, ⟨hx, hadj⟩, rfl, rfl⟩ ↦ ⟨⟨hy, hx⟩, hadj⟩⟩
    rw [hbi, Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h₂
      exact hne (Prod.mk.inj heq).1.symm)]
    have hinner : ∀ y ∈ B_l,
        #((B.filter ((torusGraph m k).Adj y)).image fun x ↦ (y, x)) = l := fun y hy ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
        ← inducedDegree_eq_card_filter_adj, (mem_degreeClass.mp hy).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hP_split : #P_all ≤ #P_good + #P_bad := by
    have hsub : P_all ⊆ P_good ∪ P_bad := fun ⟨y, x⟩ hp ↦ by
      obtain ⟨hp_prod, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hy, hx⟩ := Finset.mem_product.mp hp_prod
      by_cases hxl : inducedDegree (torusGraph m k) B x = l
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy, mem_degreeClass.mpr ⟨hx, hxl⟩⟩, hadj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_filter.mpr ⟨hx, hxl⟩⟩, hadj⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hP_bad_le : #P_bad ≤ d * #B_bad := card_adj_pairs_le_mul hreg B_l B_bad
  have hP_good_le : #P_good ≤ d ^ 2 * #R_int := by
    let N₁ := R_int.biUnion fun u ↦ (torusGraph m k).neighborFinset u
    have hN₁_le : #N₁ ≤ d * #R_int := Finset.card_biUnion_le.trans
      (by simp [card_neighborFinset_eq_degree, hreg.degree_eq, Nat.mul_comm])
    have hsub : P_good ⊆ (B_l ×ˢ N₁).filter fun p ↦ (torusGraph m k).Adj p.1 p.2 := by
      rintro ⟨y, x⟩ hp
      obtain ⟨hp_prod, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hy, hx⟩ := Finset.mem_product.mp hp_prod
      obtain ⟨u, hu, hadj_ux⟩ :=
        exists_red_interior_adj_of_adj_degreeClass hk hl1 hlm hbal hy hx hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hy, Finset.mem_biUnion.mpr ⟨u, hu, (mem_neighborFinset _ _ _).mpr hadj_ux⟩⟩, hadj⟩
    calc #P_good ≤ #((B_l ×ˢ N₁).filter fun p ↦ (torusGraph m k).Adj p.1 p.2) :=
            Finset.card_le_card hsub
      _ ≤ d * #N₁ := card_adj_pairs_le_mul hreg B_l N₁
      _ ≤ d * (d * #R_int) := Nat.mul_le_mul_left d hN₁_le
      _ = d ^ 2 * #R_int := by ring
  have hnat_ineq : #B ≤ d ^ 2 * #R_int + (d + l) * #B_bad := by
    have hlB : #B ≤ l * #B := Nat.le_mul_of_pos_left #B hl1
    have hl_sum : l * #B = l * #B_l + l * #B_bad := by rw [← hB_part, Nat.mul_add]
    have hdl : d * #B_bad + l * #B_bad = (d + l) * #B_bad := (Nat.add_mul d l #B_bad).symm
    omega
  have hreal_ineq : (#B : ℝ) ≤ (d : ℝ) ^ 2 * (#R_int : ℝ) + ((d : ℝ) + l) * (#B_bad : ℝ) := by
    exact_mod_cast hnat_ineq
  have hR_bound := card_red_interior_le hd hreg hbal.nonempty_left
  have hB_bound := card_degree_ne_le hd hreg hbal.nonempty_right l
  rw [normalizedInternalDegree_eq_of_isBalancedColoring hreg hbal] at hB_bound
  rw [← hbal.card_eq] at hB_bound hreal_ineq
  have hR_pos : (0 : ℝ) < #R := Nat.cast_pos.mpr hbal.nonempty_left.card_pos
  have hcomb : (#R : ℝ) * 1 ≤ (#R : ℝ) *
      ((d : ℝ) ^ 4 * (α - stayProb (torusGraph m k) 2 R) +
        ((d : ℝ) + l) * ((d : ℝ) ^ 2 * (stayProb (torusGraph m k) 2 B - α ^ 2) +
          ((d : ℝ) * α - (l : ℝ)) ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hR_bound (sq_nonneg (d : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hB_bound (by positivity : (0 : ℝ) ≤ (d : ℝ) + l)
    change (#R_int : ℝ) ≤ (#R : ℝ) * (d : ℝ) ^ 2 * (α - stayProb (torusGraph m k) 2 R) at hR_bound
    linarith
  exact le_of_mul_le_mul_left hcomb hR_pos

/-- For `1 ≤ l < m`, the parabolic extreme point `((l : ℝ) / (2 * m), ((l : ℝ) / (2 * m)) ^ 2)`
does not belong to `asymptoticTransitSet (torusSeq m)`. -/
theorem not_mem_asymptoticTransitSet_torusSeq_of_lt {m l : ℕ} (hl1 : 1 ≤ l) (hlm : l < m) :
    ((l : ℝ) / (2 * m), ((l : ℝ) / (2 * m)) ^ 2) ∉ asymptoticTransitSet (torusSeq m) := by
  intro hp
  have hm1 : 1 ≤ m := by omega
  set d : ℕ := 2 * m
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let u : ℝ := (l : ℝ) / d
  rw [show (l : ℝ) / (2 * (m : ℝ)) = u by dsimp [u, d]; push_cast; rfl] at hp
  let C : ℝ := (d : ℝ) ^ 4 * ((d : ℝ) + 1) + ((d : ℝ) + l) * (3 * (d : ℝ) ^ 2 + (d : ℝ) ^ 4)
  have hC_ge : 1 ≤ C := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [C]; nlinarith [pow_nonneg hd_pos.le 4]
  let δ : ℝ := 1 / (2 * C)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_one : δ ≤ 1 := by dsimp [δ]; exact (div_le_one (by linarith)).mpr (by linarith)
  obtain ⟨k, hk3, R, B, hbal, hR_err, hB_err⟩ :=
    (mem_asymptoticTransitSet_torusSeq_iff_atTop hm1 _).mp hp δ hδ_pos 3
  have hk_nat : 3 ≤ (k : ℕ) := hk3
  have hdef := one_le_torusGraph_extreme_defect hk_nat hl1 hlm hbal
  set α := normalizedInternalDegree (torusGraph m k) d R
  have hreg : (torusGraph m k).IsRegularOfDegree d := isRegularOfDegree_torusGraph hk_nat
  have _ : Nonempty (Fin m → Fin k) := ⟨fun _ ↦ ⟨0, k.pos⟩⟩
  have hα0 : 0 ≤ α := normalizedInternalDegree_nonneg hd hbal.nonempty_left
  have hα1 : α ≤ 1 := normalizedInternalDegree_le_one hd hreg hbal.nonempty_left
  have hPR_le_α : stayProb (torusGraph m k) 2 R ≤ α :=
    stayProb_two_le_normalizedInternalDegree hd hreg hbal.nonempty_left
  have hα2_le_PB : α ^ 2 ≤ stayProb (torusGraph m k) 2 B := by
    dsimp only [α]; rw [← normalizedInternalDegree_eq_of_isBalancedColoring hreg hbal]
    exact sq_normalizedInternalDegree_le_stayProb_two hd hreg hbal.nonempty_right
  change |stayProb (torusGraph m k) 2 R - u| < δ at hR_err
  change |stayProb (torusGraph m k) 2 B - u ^ 2| < δ at hB_err
  obtain ⟨hR_lo, hR_hi⟩ := abs_lt.mp hR_err
  obtain ⟨hB_lo, hB_hi⟩ := abs_lt.mp hB_err
  have hdu : (d : ℝ) * u = l := mul_div_cancel₀ (l : ℝ) hd_pos.ne'
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg l) hd_pos.le
  have hu1 : u ≤ 1 := (div_le_one hd_pos).mpr (Nat.cast_le.mpr (by omega))
  have hl_ge1 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hα_sub_u : α - u < (d : ℝ) * δ := by
    rcases le_or_gt u α with hle | hgt
    · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (d : ℝ) * (α + u) by nlinarith)
        (sub_nonneg.mpr hle)]
    · linarith [mul_pos hd_pos hδ_pos]
  have h_term1 : α - stayProb (torusGraph m k) 2 R < ((d : ℝ) + 1) * δ := by linarith
  have h_term2 : stayProb (torusGraph m k) 2 B - α ^ 2 < 3 * δ := by
    have hdiff_sq : u ^ 2 - α ^ 2 < 2 * δ := by
      rcases le_or_gt u α with hle | hgt
      · nlinarith
      · nlinarith [show u + α ≤ 2 by linarith, show u - α < δ by linarith]
    linarith
  have h_term3 : ((d : ℝ) * α - (l : ℝ)) ^ 2 ≤ (d : ℝ) ^ 4 * δ := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have habs : |(d : ℝ) * (α - u)| ≤ (d : ℝ) ^ 2 * δ := by
      rw [abs_mul, abs_of_pos hd_pos]
      calc (d : ℝ) * |α - u| ≤ (d : ℝ) * ((d : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith, hα_sub_u.le⟩) hd_pos.le
        _ = (d : ℝ) ^ 2 * δ := by ring
    calc ((d : ℝ) * α - (l : ℝ)) ^ 2 = |(d : ℝ) * (α - u)| ^ 2 := by
            rw [show (d : ℝ) * α - (l : ℝ) = (d : ℝ) * (α - u) by linarith, sq_abs]
      _ ≤ ((d : ℝ) ^ 2 * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (d : ℝ) ^ 4 * δ ^ 2 := by ring
      _ ≤ (d : ℝ) ^ 4 * δ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hrhs_lt : (d : ℝ) ^ 4 * (α - stayProb (torusGraph m k) 2 R) +
      ((d : ℝ) + l) * ((d : ℝ) ^ 2 * (stayProb (torusGraph m k) 2 B - α ^ 2) +
        ((d : ℝ) * α - (l : ℝ)) ^ 2) < C * δ := by
    have hm1' := mul_lt_mul_of_pos_left h_term1 (by positivity : (0 : ℝ) < (d : ℝ) ^ 4)
    have hm2' := mul_lt_mul_of_pos_left h_term2 (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)
    have hm23 := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hm2' h_term3)
      (by positivity : (0 : ℝ) < (d : ℝ) + l)
    dsimp [C]; linarith
  have hCδ : C * δ = 1 / 2 := by dsimp [δ]; field_simp [show C ≠ 0 by linarith]
  linarith

/-- Swapped extreme-point exclusion: for `1 ≤ l < m`,
`(((l : ℝ) / (2 * m)) ^ 2, (l : ℝ) / (2 * m))` does not belong to
`asymptoticTransitSet (torusSeq m)`. -/
theorem swap_not_mem_asymptoticTransitSet_torusSeq_of_lt {m l : ℕ} (hl1 : 1 ≤ l) (hlm : l < m) :
    (((l : ℝ) / (2 * m)) ^ 2, (l : ℝ) / (2 * m)) ∉ asymptoticTransitSet (torusSeq m) :=
  fun hp ↦ not_mem_asymptoticTransitSet_torusSeq_of_lt hl1 hlm (swap_mem_asymptoticTransitSet hp)

end ExtremePointExclusion

/-! ### 3. Full $D_d$ Attainment from Finite Exact Covers and `cubicCoverGraph` -/

section DisjointCopiesExactCover

/-- Red colour class on `disjointCopies (2 * d) G` assigning `S` to the first `d + r` copies and
`Finset.univ` to the remaining `d - r` copies. -/
def exactCoverCopiesRed (d r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset (Fin (2 * d) × V) :=
  disjointCopiesSet fun j ↦ if j.val < d + r then S else Finset.univ

lemma exactCoverCopiesRed_def (d r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    exactCoverCopiesRed d r S =
      disjointCopiesSet fun j ↦ if j.val < d + r then S else Finset.univ := by rfl

@[simp, grind =] lemma mem_exactCoverCopiesRed {d r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {p : Fin (2 * d) × V} :
    p ∈ exactCoverCopiesRed d r S ↔ (p.1.val < d + r → p.2 ∈ S) := by
  rw [exactCoverCopiesRed_def, mem_disjointCopiesSet]; split_ifs with h <;> simp [h]

private lemma sum_fin_two_mul_ite {M : Type*} [AddCommMonoid M] {d r : ℕ} (hr : r ≤ d)
    (c₁ c₂ : M) : (∑ j : Fin (2 * d), if j.val < d + r then c₁ else c₂) =
      (d + r) • c₁ + (d - r) • c₂ := by
  let e : Fin ((d + r) + (d - r)) ≃ Fin (2 * d) := finCongr (by omega)
  rw [← e.sum_comp]
  have hval : ∀ j : Fin ((d + r) + (d - r)), (e j).val = j.val := fun _ ↦ rfl
  simp_rw [hval]; rw [Fin.sum_univ_add]; simp

/-- Given an independent exact `r`-cover `S` (`r ≤ d`) of a nonempty `d`-regular graph `G`
(`0 < d`), colouring `d + r` copies in `disjointCopies (2 * d) G` by `(S, Sᶜ)` and `d - r` copies
by `(Finset.univ, ∅)` forms a balanced $2$-colouring with exact $2$-step stay probability pair
`(((d - r : ℕ) : ℝ) / d, (((d - r : ℕ) : ℝ) / d) ^ 2)`. -/
theorem stayProbPair_exactCoverCopiesRed {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d r : ℕ} (hd : 0 < d) (hr : r ≤ d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) {S : Finset V}
    (hcov : IsIndepExactCover G r (S : Set V)) :
    IsBalancedColoring (exactCoverCopiesRed d r S) (exactCoverCopiesRed d r S)ᶜ ∧
      stayProbPair (disjointCopies (2 * d) G) 2
        (exactCoverCopiesRed d r S) (exactCoverCopiesRed d r S)ᶜ =
        (((d - r : ℕ) : ℝ) / d, (((d - r : ℕ) : ℝ) / d) ^ 2) := by
  set R := exactCoverCopiesRed d r S with hR_def
  have hcov_card := add_mul_card_eq_of_isIndepExactCover hreg hcov
  obtain ⟨hind, hexact⟩ := isIndepExactCover_coe_iff.mp hcov
  have hcardR : #R = d * Fintype.card V := by
    rw [hR_def, exactCoverCopiesRed_def, card_disjointCopiesSet]
    simp_rw [show ∀ j : Fin (2 * d), #(if j.val < d + r then S else (Finset.univ : Finset V)) =
      if j.val < d + r then #S else Fintype.card V from fun _ ↦ by split_ifs <;> simp]
    rw [sum_fin_two_mul_ite hr, smul_eq_mul, smul_eq_mul, hcov_card, ← Nat.add_mul]
    congr 1; omega
  have hbal : IsBalancedColoring R Rᶜ := isBalancedColoring_compl
    (by rw [hcardR, Fintype.card_prod, Fintype.card_fin]; ring)
  have _ : Nonempty (Fin (2 * d) × V) := ⟨(⟨0, by omega⟩, Classical.arbitrary V)⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := V)).ne'
  have hprobR : stayProb (disjointCopies (2 * d) G) 2 R = ((d - r : ℕ) : ℝ) / d := by
    rw [stayProb_two_disjointCopies hreg hd hbal.nonempty_left, hcardR]
    have hslice : ∀ j : Fin (2 * d),
        (∑ v ∈ copySlice R j, (inducedDegree G (copySlice R j) v : ℝ) ^ 2) =
          if j.val < d + r then 0 else (Fintype.card V : ℝ) * (d : ℝ) ^ 2 := fun j ↦ by
      rw [hR_def, exactCoverCopiesRed_def, copySlice_disjointCopiesSet]
      split_ifs with hj
      · exact Finset.sum_eq_zero fun v hv ↦ by
          simp [inducedDegree_eq_zero_iff.mpr fun u hu hadj ↦ hind hv hu hadj.ne hadj]
      · simp [hreg.degree_eq]
    simp_rw [hslice]
    rw [sum_fin_two_mul_ite hr, smul_zero, zero_add, nsmul_eq_mul]; push_cast; field_simp
  have hprobB : stayProb (disjointCopies (2 * d) G) 2 Rᶜ = (((d - r : ℕ) : ℝ) / d) ^ 2 := by
    rw [stayProb_two_disjointCopies hreg hd hbal.nonempty_right, ← hbal.card_eq, hcardR]
    have hslice : ∀ j : Fin (2 * d),
        (∑ v ∈ copySlice Rᶜ j, (inducedDegree G (copySlice Rᶜ j) v : ℝ) ^ 2) =
          if j.val < d + r then (#(Sᶜ) : ℝ) * ((d - r : ℕ) : ℝ) ^ 2 else 0 := fun j ↦ by
      rw [copySlice_compl, hR_def, exactCoverCopiesRed_def, copySlice_disjointCopiesSet]
      split_ifs with hj
      · have hdeg_c : ∀ v ∈ Sᶜ, inducedDegree G Sᶜ v = d - r := fun v hv ↦ by
          have hsum := (inducedDegree_add_inducedDegree_compl G S v).trans (hreg.degree_eq v)
          have hS := hexact v (Finset.mem_compl.mp hv); omega
        rw [Finset.sum_congr rfl fun v hv ↦ by rw [hdeg_c v hv], Finset.sum_const, nsmul_eq_mul]
      · simp
    simp_rw [hslice]
    rw [sum_fin_two_mul_ite hr, smul_zero, add_zero, nsmul_eq_mul]
    have hcompl_mul : (d + r) * #(Sᶜ) = d * Fintype.card V := Nat.add_right_cancel (calc
      (d + r) * #(Sᶜ) + r * Fintype.card V
          = (d + r) * #(Sᶜ) + (d + r) * #S := by rw [hcov_card]
        _ = (d + r) * Fintype.card V := by
              rw [← Nat.mul_add, Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ S)]
        _ = d * Fintype.card V + r * Fintype.card V := Nat.add_mul d r _)
    have hcompl_real : ((d + r : ℕ) : ℝ) * (#(Sᶜ) : ℝ) = (d : ℝ) * Fintype.card V := by
      exact_mod_cast hcompl_mul
    rw [← mul_assoc, hcompl_real]; push_cast; field_simp
  exact ⟨hbal, by rw [stayProbPair_def, hprobR, hprobB]⟩

/-- For `l ≤ d`, an independent exact `(d - l)`-cover of a nonempty `d`-regular graph `G`
(`0 < d`) yields a balanced $2$-colouring of `disjointCopies (2 * d) G` with exact $2$-step stay
probability pair `((l : ℝ) / d, ((l : ℝ) / d) ^ 2)`. -/
theorem exists_stayProbPair_disjointCopies_of_isIndepExactCover {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {d l : ℕ} (hd : 0 < d) (hl : l ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d)
    {S : Finset V} (hcov : IsIndepExactCover G (d - l) (S : Set V)) :
    ∃ R B : Finset (Fin (2 * d) × V), IsBalancedColoring R B ∧
      stayProbPair (disjointCopies (2 * d) G) 2 R B = ((l : ℝ) / d, ((l : ℝ) / d) ^ 2) := by
  obtain ⟨hbal, hp⟩ := stayProbPair_exactCoverCopiesRed hd (Nat.sub_le d l) hreg hcov
  rw [show d - (d - l) = l by omega] at hp
  exact ⟨_, _, hbal, hp⟩

/-- If a finite nonempty `d`-regular graph `G` (`0 < d`) admits an independent exact `r`-cover for
every `r ≤ d`, then the $2$-step asymptotic transit set of `(disjointCopies k G)_{k ≥ 1}` equals
the full bound region `transitBoundRegion d`. -/
theorem asymptoticTransitSet_disjointCopies_eq_transitBoundRegion {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {d : ℕ} (hd : 0 < d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d)
    (hcov : ∀ r ≤ d, ∃ S : Finset V, IsIndepExactCover G r (S : Set V)) :
    asymptoticTransitSet (fun k : ℕ+ ↦ disjointCopies k G) = transitBoundRegion d := by
  have _ : ∀ k : ℕ+, Nonempty (Fin k × V) := fun k ↦ ⟨(⟨0, k.pos⟩, Classical.arbitrary V)⟩
  refine Set.Subset.antisymm
    (asymptoticTransitSet_subset_transitBoundRegion hd
      fun k ↦ isRegularOfDegree_disjointCopies k hreg) ?_
  have hgen : ∀ l ≤ d, ((l : ℝ) / d, ((l : ℝ) / d) ^ 2) ∈
      asymptoticTransitSet (fun k : ℕ+ ↦ disjointCopies k G) := fun l hl ↦ by
    obtain ⟨S, hS⟩ := hcov (d - l) (Nat.sub_le d l)
    obtain ⟨R, B, hbal, hp⟩ :=
      exists_stayProbPair_disjointCopies_of_isIndepExactCover hd hl hreg hS
    have hmem := stayProbPair_mem_asymptoticTransitSet
      (fun k : ℕ+ ↦ disjointCopies k G) ⟨2 * d, by omega⟩ hbal
    change stayProbPair (disjointCopies (2 * d) G) 2 R B ∈ _ at hmem
    rwa [hp] at hmem
  rw [transitBoundRegion_def]
  refine symConvexHull_minimal (convex_asymptoticTransitSet_disjointCopies hd hreg) ?_ ?_
  · rintro _ ⟨l, ⟨_, hl⟩, rfl⟩; exact hgen l hl
  · rintro _ ⟨l, ⟨_, hl⟩, rfl⟩; exact swap_mem_asymptoticTransitSet (hgen l hl)

/-- The sequence of disjoint copies of the $40$-vertex $3$-regular graph `cubicCoverGraph`
attains the full $3$-regular bound region `transitBoundRegion 3`. -/
theorem asymptoticTransitSet_disjointCopies_cubicCoverGraph :
    asymptoticTransitSet (fun k : ℕ+ ↦ disjointCopies k cubicCoverGraph) =
      transitBoundRegion 3 :=
  asymptoticTransitSet_disjointCopies_eq_transitBoundRegion (by decide)
    isRegularOfDegree_cubicCoverGraph fun _ hr ↦ exists_isIndepExactCover_cubicCoverGraph hr

/-- Connectedness counterexample: although `cubicCoverGraph` contains independent exact $r$-covers
for every $0 \le r \le 3$, a single copy of `cubicCoverGraph` admits no balanced $2$-colouring
achieving the extreme point `(1 / 3, 1 / 9)` of `transitBoundRegion 3`. -/
theorem not_exists_isBalancedColoring_cubicCoverGraph_one_third :
    ¬∃ R B : Finset (Bool × Fin 20),
      IsBalancedColoring R B ∧ stayProbPair cubicCoverGraph 2 R B = (1 / 3, 1 / 9) := by
  rintro ⟨R, B, hbal, hp⟩
  refine stayProbPair_ne_extreme_of_connected (d := 3) (l := 1) (by decide) (by decide)
    isRegularOfDegree_cubicCoverGraph connected_cubicCoverGraph hbal ?_
  convert hp using 1; norm_num

end DisjointCopiesExactCover

end Papers.arxiv_2307_06054
