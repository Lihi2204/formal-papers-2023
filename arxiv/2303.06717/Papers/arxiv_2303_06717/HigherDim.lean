module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.InclusionExclusion
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Translational Tilings of Contiguous Boxes

Formalizes Section 5 ("Extending to $\mathbb{Z}^d$") of Jesse Stern,
*On the Number of Distinct Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed
Size* (`arXiv:2303.06717`):

- `lemma_overlap`: $1$-dimensional overlap lemma and its swap/product versions.
- `box_tiling_eq_piFinset` and `lemma_dDim`: Cartesian-product factorization,
  cardinality formula, and $d$-dimensional overlap property for contiguous boxes.
- `card_tilings_box_le_interval` and `lemma_dcount`: mixed-radix flattening
  injection showing $|\mathcal{T}(\alpha, [x_1] \times \cdots \times [x_d])| \le
  |\mathcal{T}(\alpha, [\prod_i x_i])|$.
- `cor_nodeq_witness` and `cor_nodeq`: strict inequality at
  $C = [3] \times [2]$, $\alpha = 2$.
-/

public section

open scoped Pointwise BigOperators

namespace Papers.arxiv_2303_06717

/-! ### 1. Overlap Lemma and Product Intersections -/

private lemma mem_add_singleton {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {m x : G} : x ∈ S + {m} ↔ x - m ∈ S := by
  simp only [Finset.mem_add, Finset.mem_singleton]
  exact ⟨fun ⟨a, ha, _, hb, hax⟩ ↦ by subst hb; simpa [← hax] using ha,
    fun h ↦ ⟨x - m, h, m, rfl, sub_add_cancel x m⟩⟩

private lemma card_inter_lt_of_not_subset {ι : Type*} [DecidableEq ι]
    {S T : Finset ι} (h : ¬ T ⊆ S) : (S ∩ T).card < T.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_right, fun heq ↦ h (heq ▸ Finset.inter_subset_left)⟩)

private lemma piFinset_add_singleton {d : ℕ} (S : Fin d → Finset ℤ) (u : Fin d → ℤ) :
    Fintype.piFinset S + {u} = Fintype.piFinset fun i ↦ S i + {u i} := by
  ext x; simp only [mem_add_singleton, Fintype.mem_piFinset, Pi.sub_apply]

private lemma piFinset_inter {d : ℕ} (S T : Fin d → Finset ℤ) :
    Fintype.piFinset S ∩ Fintype.piFinset T = Fintype.piFinset fun i ↦ S i ∩ T i := by
  ext x; simp only [Finset.mem_inter, Fintype.mem_piFinset, forall_and]

private lemma piFinset_add {d : ℕ} (S T : Fin d → Finset ℤ) :
    Fintype.piFinset S + Fintype.piFinset T = Fintype.piFinset fun i ↦ S i + T i := by
  classical
  ext x; simp only [Finset.mem_add, Fintype.mem_piFinset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i; exact ⟨a i, ha i, b i, hb i, rfl⟩
  · intro hx; choose a ha b hb hab using hx; exact ⟨a, ha, b, hb, funext hab⟩

private lemma image_eval_piFinset {d : ℕ} {S : Fin d → Finset ℤ}
    (hS : ∀ i, (S i).Nonempty) (i : Fin d) :
    (Fintype.piFinset S).image (fun v ↦ v i) = S i := by
  classical
  ext x; simp only [Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv i
  · intro hx
    refine ⟨Function.update (fun j ↦ (hS j).choose) i x, fun j ↦ ?_, by simp⟩
    by_cases hji : j = i
    · subst hji; simpa using hx
    · simp only [Function.update_of_ne hji]; exact (hS j).choose_spec

private lemma subset_of_piFinset_subset {d : ℕ} {S T : Fin d → Finset ℤ}
    (hS : ∀ i, (S i).Nonempty) (hsub : Fintype.piFinset S ⊆ Fintype.piFinset T) (i : Fin d) :
    S i ⊆ T i := fun s hs ↦ by
  rw [← image_eval_piFinset hS i] at hs
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
  exact Fintype.mem_piFinset.mp (hsub hv) i

/-- Shifted $1$-dimensional palindromic intersection: if $(A, B) \in \mathcal{T}(\alpha, [n])$
with $A + \{u\} \subseteq [n]$ and $B + \{v\} \subseteq [n]$, then
$|(A + \{u\}) \cap (B + \{v\})| = 1$. -/
lemma card_inter_add_singleton_eq_one {α n : ℕ} (hα : 0 < α) (hn : 0 < n) {A B : Finset ℤ}
    (hp : (A, B) ∈ tilings α (interval n)) {u v : ℤ}
    (hu : A + {u} ⊆ interval n) (hv : B + {v} ⊆ interval n) :
    ((A + {u}) ∩ (B + {v})).card = 1 := by
  obtain ⟨hT, hcan, _⟩ := (mem_tilings hα).mp hp
  obtain ⟨hA, hB, hmax, _, hpalB⟩ := palindromic_of_mem_tilings hα hn hp
  set M_A := A.max' hA; set M_B := B.max' hB
  have h1u := mem_interval.mp (hu (Finset.add_mem_add
    (one_mem_fst_of_mem_tilings_interval hp) (Finset.mem_singleton_self u)))
  have hAu := mem_interval.mp (hu (Finset.add_mem_add
    (Finset.max'_mem A hA) (Finset.mem_singleton_self u)))
  have h0v := mem_interval.mp (hv (Finset.add_mem_add
    hcan.zero_mem (Finset.mem_singleton_self v)))
  have hBv := mem_interval.mp (hv (Finset.add_mem_add
    (Finset.max'_mem B hB) (Finset.mem_singleton_self v)))
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀, hab₀⟩, huniq⟩ :=
    hT.existsUnique_add (mem_interval.mpr ⟨by omega, by omega⟩ : v + M_B - u ∈ interval n)
  have hinter : (A + {u}) ∩ (B + {v}) = {a₀ + u} := by
    ext x; simp only [Finset.mem_inter, mem_add_singleton, Finset.mem_singleton]
    refine ⟨fun ⟨hxA, hxB⟩ ↦ ?_, ?_⟩
    · have h1 := congrArg Prod.fst (huniq (x - u, M_B - (x - v))
        ⟨hxA, (hpalB (x - v)).mp hxB, by ring⟩)
      dsimp only at h1; omega
    · rintro rfl
      refine ⟨by simpa using ha₀, ?_⟩
      rw [show a₀ + u - v = M_B - b₀ by omega]
      exact (hpalB b₀).mp hb₀
  rw [hinter, Finset.card_singleton]

/-- Lemma: for any $(A, B) \in \mathcal{T}(\alpha, [n])$ and any
$m \in \mathbb{Z}$, either $|A \cap (B + \{m\})| = 1$ or
$|[n] \cap (B + \{m\})| < |B + \{m\}|$. -/
theorem lemma_overlap {α n : ℕ} (hα : 0 < α) (hn : 0 < n) {A B : Finset ℤ}
    (hp : (A, B) ∈ tilings α (interval n)) (m : ℤ) :
    (A ∩ (B + {m})).card = 1 ∨ (interval n ∩ (B + {m})).card < (B + {m}).card := by
  by_cases hsub : B + {m} ⊆ interval n
  · left
    have hA0 : A + ({0} : Finset ℤ) = A := by ext x; simp [mem_add_singleton]
    have h := card_inter_add_singleton_eq_one hα hn hp
      (hA0.symm ▸ subset_of_mem_tilings hp) hsub
    rwa [hA0] at h
  · exact Or.inr (card_inter_lt_of_not_subset hsub)

/-- Dual overlap lemma (swapping $A$ and $B$): for $(A, B) \in \mathcal{T}(\alpha, [n])$ and
$m \in \mathbb{Z}$, either $|(A + \{m\}) \cap B| = 1$ or
$|[0, n - 1] \cap (A + \{m\})| < |A + \{m\}|$. -/
lemma lemma_overlap_swap {α n : ℕ} (hα : 0 < α) (hn : 0 < n) {A B : Finset ℤ}
    (hp : (A, B) ∈ tilings α (interval n)) (m : ℤ) :
    ((A + {m}) ∩ B).card = 1 ∨
      (Finset.Icc (0 : ℤ) ((n : ℤ) - 1) ∩ (A + {m})).card < (A + {m}).card := by
  by_cases hsub : A + {m} ⊆ Finset.Icc (0 : ℤ) ((n : ℤ) - 1)
  · left
    have hu : A + {m + 1} ⊆ interval n := fun x hx ↦ by
      have hb := Finset.mem_Icc.mp (hsub (mem_add_singleton.mpr (by
        have := mem_add_singleton.mp hx; rwa [show x - 1 - m = x - (m + 1) by ring])))
      exact mem_interval.mpr ⟨by omega, by omega⟩
    have hv : B + {1} ⊆ interval n := fun x hx ↦ by
      have hb := mem_Icc_of_mem_snd_tilings_interval hp (mem_add_singleton.mp hx)
      exact mem_interval.mpr ⟨by omega, by omega⟩
    have himg : ((A + {m}) ∩ B).image (· + 1) = (A + {m + 1}) ∩ (B + {1}) := by
      ext x; simp only [Finset.mem_image, Finset.mem_inter, mem_add_singleton]
      constructor
      · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
        exact ⟨by rwa [show y + 1 - (m + 1) = y - m by ring], by simpa using hyB⟩
      · rintro ⟨hxA, hxB⟩
        exact ⟨x - 1, ⟨by rwa [show x - 1 - m = x - (m + 1) by ring], hxB⟩, sub_add_cancel x 1⟩
    have hcard := Finset.card_image_of_injective ((A + {m}) ∩ B) (add_left_injective (1 : ℤ))
    rw [← hcard, himg]
    exact card_inter_add_singleton_eq_one hα hn hp hu hv
  · exact Or.inr (card_inter_lt_of_not_subset hsub)

/-- Shifted $d$-dimensional intersection for Cartesian-product tilings of `box n`. -/
lemma card_inter_piFinset_add_singleton_eq_one {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 0 < n i)
    {As Bs : Fin d → Finset ℤ}
    (hp : ∀ i, (As i, Bs i) ∈ tilings (As i).card (interval (n i)))
    (hA : ∀ i, 0 < (As i).card) {u v : Fin d → ℤ}
    (hu : Fintype.piFinset As + {u} ⊆ box n) (hv : Fintype.piFinset Bs + {v} ⊆ box n) :
    ((Fintype.piFinset As + {u}) ∩ (Fintype.piFinset Bs + {v})).card = 1 := by
  rw [piFinset_add_singleton, piFinset_add_singleton, piFinset_inter, Fintype.card_piFinset]
  rw [piFinset_add_singleton, box_def] at hu hv
  have hAu : ∀ i, (As i + {u i}).Nonempty := fun i ↦
    let ⟨a, ha⟩ := Finset.card_pos.mp (hA i)
    ⟨a + u i, Finset.add_mem_add ha (Finset.mem_singleton_self _)⟩
  have hBv : ∀ i, (Bs i + {v i}).Nonempty := fun i ↦
    ⟨0 + v i, Finset.add_mem_add ((mem_tilings (hA i)).mp (hp i)).2.1.zero_mem
      (Finset.mem_singleton_self _)⟩
  exact Finset.prod_eq_one fun i _ ↦ card_inter_add_singleton_eq_one (hA i) (hn i) (hp i)
    (subset_of_piFinset_subset hAu hu i) (subset_of_piFinset_subset hBv hv i)

/-- $d$-dimensional overlap property for any Cartesian-product tiling of `box n`. -/
lemma overlap_piFinset {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 0 < n i)
    {As Bs : Fin d → Finset ℤ}
    (hp : ∀ i, (As i, Bs i) ∈ tilings (As i).card (interval (n i)))
    (hA : ∀ i, 0 < (As i).card) (m : Fin d → ℤ) :
    (Fintype.piFinset As ∩ (Fintype.piFinset Bs + {m})).card = 1 ∨
      (box n ∩ (Fintype.piFinset Bs + {m})).card < (Fintype.piFinset Bs + {m}).card := by
  by_cases hsub : Fintype.piFinset Bs + {m} ⊆ box n
  · left
    have hA0 : Fintype.piFinset As + ({0} : Finset (Fin d → ℤ)) = Fintype.piFinset As := by
      ext x; simp [mem_add_singleton]
    have hAsub : Fintype.piFinset As + {0} ⊆ box n := fun x hx ↦ by
      rw [hA0, Fintype.mem_piFinset] at hx
      exact mem_box.mpr fun i ↦ mem_interval.mp (subset_of_mem_tilings (hp i) (hx i))
    have h := card_inter_piFinset_add_singleton_eq_one hn hp hA hAsub hsub
    rwa [hA0] at h
  · exact Or.inr (card_inter_lt_of_not_subset hsub)

/-! ### 2. Cartesian-Product Characterization -/

private lemma const_one_mem_fst_of_mem_tilings_box {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 0 < n i)
    {α : ℕ} (hα : 0 < α) {A B : Finset (Fin d → ℤ)} (hp : (A, B) ∈ tilings α (box n)) :
    (fun _ : Fin d ↦ (1 : ℤ)) ∈ A := by
  obtain ⟨hT, hcan, _⟩ := (mem_tilings hα).mp hp
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (hT.add_eq.symm ▸ const_one_mem_box hn)
  have ha_eq : a = fun _ : Fin d ↦ (1 : ℤ) := funext fun i ↦ by
    have := (mem_box.mp (subset_of_mem_tilings hp ha) i).1
    have : (0 : ℤ) ≤ b i := hcan.nonneg hb i
    have : a i + b i = 1 := congr_fun hab i
    omega
  rwa [← ha_eq]

private abbrev snocVec {d : ℕ} (u : Fin d → ℤ) (z : ℤ) : Fin (d + 1) → ℤ :=
  Fin.snoc (α := fun _ ↦ ℤ) u z

private lemma snocVec_add {d : ℕ} (u v : Fin d → ℤ) (z w : ℤ) :
    snocVec u z + snocVec v w = snocVec (u + v) (z + w) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocVec]

private lemma snocVec_mem_box {d : ℕ} {n : Fin (d + 1) → ℕ} {u : Fin d → ℤ} {z : ℤ} :
    snocVec u z ∈ box n ↔ u ∈ box (Fin.init n) ∧ z ∈ interval (n (Fin.last d)) := by
  simp only [mem_box, mem_interval]
  exact ⟨fun h ↦ ⟨fun j ↦ by simpa [snocVec, Fin.init] using h j.castSucc,
      by simpa [snocVec] using h (Fin.last d)⟩,
    fun ⟨hu, hz⟩ i ↦ Fin.lastCases (by simpa [snocVec] using hz)
      (fun j ↦ by simpa [snocVec, Fin.init] using hu j) i⟩

private def lastSlice {d : ℕ} (S : Finset (Fin (d + 1) → ℤ)) (z : ℤ) : Finset (Fin d → ℤ) :=
  (S.filter fun v ↦ v (Fin.last d) = z).image Fin.init

private lemma mem_lastSlice {d : ℕ} {S : Finset (Fin (d + 1) → ℤ)} {z : ℤ} {u : Fin d → ℤ} :
    u ∈ lastSlice S z ↔ snocVec u z ∈ S := by
  simp only [lastSlice, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨hv, hvz⟩, rfl⟩; rwa [← hvz, snocVec, Fin.snoc_init_self]
  · intro h; exact ⟨snocVec u z, ⟨h, by simp [snocVec]⟩, by simp [snocVec]⟩

private lemma init_mem_lastSlice {d : ℕ} {S : Finset (Fin (d + 1) → ℤ)} {v : Fin (d + 1) → ℤ}
    {z : ℤ} (hv : v ∈ S) (hz : v (Fin.last d) = z) : Fin.init v ∈ lastSlice S z :=
  mem_lastSlice.mpr (by rwa [← hz, snocVec, Fin.snoc_init_self])

private lemma eq_piFinset_snoc_of_lastSlice {d : ℕ} {S : Finset (Fin (d + 1) → ℤ)}
    {Ss' : Fin d → Finset ℤ}
    (hslice : ∀ z ∈ S.image (fun v ↦ v (Fin.last d)), lastSlice S z = Fintype.piFinset Ss') :
    S = Fintype.piFinset (Fin.snoc (α := fun _ ↦ Finset ℤ) Ss'
      (S.image fun v ↦ v (Fin.last d))) := by
  ext v; rw [Fintype.mem_piFinset]
  constructor
  · intro hv
    have hlast : v (Fin.last d) ∈ S.image (fun v ↦ v (Fin.last d)) := Finset.mem_image_of_mem _ hv
    have hinit : Fin.init v ∈ Fintype.piFinset Ss' :=
      hslice _ hlast ▸ init_mem_lastSlice hv rfl
    exact fun i ↦ Fin.lastCases (by simpa using hlast)
      (fun j ↦ by simpa [Fin.init] using Fintype.mem_piFinset.mp hinit j) i
  · intro hv
    have hlast : v (Fin.last d) ∈ S.image (fun v ↦ v (Fin.last d)) := by simpa using hv (Fin.last d)
    have hinit : Fin.init v ∈ Fintype.piFinset Ss' :=
      Fintype.mem_piFinset.mpr fun j ↦ by simpa [Fin.init] using hv j.castSucc
    rw [← hslice _ hlast, mem_lastSlice, snocVec, Fin.snoc_init_self] at hinit
    exact hinit

/-- Every valid canonical tiling $(A, B) \in \mathcal{T}(\alpha, [n_1] \times \cdots \times [n_d])$
with $n_i > 0$ factors as a Cartesian product $A = \prod_i A_i$, $B = \prod_i B_i$ with
$(A_i, B_i) \in \mathcal{T}(|A_i|, [n_i])$. -/
theorem box_tiling_eq_piFinset : ∀ {d : ℕ} {n : Fin d → ℕ}, (∀ i, 0 < n i) →
    ∀ {α : ℕ}, 0 < α → ∀ {A B : Finset (Fin d → ℤ)}, (A, B) ∈ tilings α (box n) →
      ∃ (As Bs : Fin d → Finset ℤ),
        A = Fintype.piFinset As ∧
        B = Fintype.piFinset Bs ∧
        (∀ i, (As i, Bs i) ∈ tilings (As i).card (interval (n i))) ∧
        (∀ i, 0 < (As i).card) ∧
        ∏ i, (As i).card = α
  | 0, _, _, α, hα, A, B, hp => by
    obtain ⟨_, hcan, hAcard⟩ := (mem_tilings hα).mp hp
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (hAcard.symm ▸ hα)
    have hAeq : A = Fintype.piFinset (Fin.elim0 : Fin 0 → Finset ℤ) := by
      ext v; rw [Fintype.mem_piFinset]
      exact ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim v a ▸ ha⟩
    have hBeq : B = Fintype.piFinset (Fin.elim0 : Fin 0 → Finset ℤ) := by
      ext v; rw [Fintype.mem_piFinset]
      exact ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim v (0 : Fin 0 → ℤ) ▸ hcan.zero_mem⟩
    refine ⟨Fin.elim0, Fin.elim0, hAeq, hBeq, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    rw [← hAcard, hAeq, Fintype.card_piFinset]
  | d + 1, n, hn, α, hα, A, B, hp => by
    classical
    obtain ⟨hT, hcan, hAcard⟩ := (mem_tilings hα).mp hp
    have h1A := const_one_mem_fst_of_mem_tilings_box hn hα hp
    set n' : Fin d → ℕ := Fin.init n; set m : ℕ := n (Fin.last d)
    have hn' : ∀ i : Fin d, 0 < n' i := fun i ↦ hn i.castSucc
    have hm : 0 < m := hn (Fin.last d)
    have hA_bd : ∀ {a}, a ∈ A → 1 ≤ a (Fin.last d) ∧ a (Fin.last d) ≤ m :=
      fun ha ↦ mem_box.mp (subset_of_mem_tilings hp ha) (Fin.last d)
    have hB_bd : ∀ {b}, b ∈ B → 0 ≤ b (Fin.last d) ∧ b (Fin.last d) ≤ (m : ℤ) - 1 := fun hb ↦ by
      have hsum := mem_box.mp (hT.add_mem h1A hb) (Fin.last d)
      simp only [Pi.add_apply] at hsum; exact ⟨hcan.nonneg hb (Fin.last d), by omega⟩
    have hslice_sub : ∀ {z w : ℤ}, lastSlice A z + lastSlice B w ⊆ box n' := fun hx ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      have hmem := hT.add_mem (mem_lastSlice.mp hu) (mem_lastSlice.mp hv)
      rw [snocVec_add, snocVec_mem_box] at hmem; exact hmem.1
    have hslice_valid : ∀ {z w : ℤ}, box n' ⊆ lastSlice A z + lastSlice B w →
        IsValidTiling (lastSlice A z) (lastSlice B w) (box n') := by
      intro z w hcov
      rw [isValidTiling_iff_add_subset_and_injOn]
      refine ⟨Finset.Subset.antisymm hslice_sub hcov, fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq ↦ ?_⟩
      have hfull : snocVec u₁ z + snocVec v₁ w = snocVec u₂ z + snocVec v₂ w := by
        rw [snocVec_add, snocVec_add, heq]
      have ⟨h1, h2⟩ := hT.add_injOn (mem_lastSlice.mp hu₁) (mem_lastSlice.mp hv₁)
        (mem_lastSlice.mp hu₂) (mem_lastSlice.mp hv₂) hfull
      exact ⟨by simpa [snocVec] using congrArg Fin.init h1,
        by simpa [snocVec] using congrArg Fin.init h2⟩
    have hslice_disj : ∀ {z k₁ k₂ : ℤ} {u₁ v₁ u₂ v₂ : Fin d → ℤ}, k₁ ≠ k₂ →
        u₁ ∈ lastSlice A k₁ → v₁ ∈ lastSlice B (z - k₁) →
        u₂ ∈ lastSlice A k₂ → v₂ ∈ lastSlice B (z - k₂) → u₁ + v₁ ≠ u₂ + v₂ := by
      intro z k₁ k₂ u₁ v₁ u₂ v₂ hne hu₁ hv₁ hu₂ hv₂ heq
      have hfull : snocVec u₁ k₁ + snocVec v₁ (z - k₁) = snocVec u₂ k₂ + snocVec v₂ (z - k₂) := by
        rw [snocVec_add, snocVec_add, heq, add_sub_cancel, add_sub_cancel]
      have h1 := (hT.add_injOn (mem_lastSlice.mp hu₁) (mem_lastSlice.mp hv₁)
        (mem_lastSlice.mp hu₂) (mem_lastSlice.mp hv₂) hfull).1
      exact hne (by simpa [snocVec] using congr_fun h1 (Fin.last d))
    have hbase_T : IsValidTiling (lastSlice A 1) (lastSlice B 0) (box n') :=
      hslice_valid fun x hx ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
          (hT.add_eq.symm ▸ snocVec_mem_box.mpr ⟨hx, one_mem_interval hm⟩)
        have := (hA_bd ha).1; have := (hB_bd hb).1
        have : a (Fin.last d) + b (Fin.last d) = 1 := by
          simpa [snocVec] using congr_fun hab (Fin.last d)
        exact Finset.mem_add.mpr ⟨Fin.init a, init_mem_lastSlice ha (by omega),
          Fin.init b, init_mem_lastSlice hb (by omega),
          funext fun j ↦ by simpa [snocVec, Fin.init] using congr_fun hab j.castSucc⟩
    have hbase_can : IsCanonical (lastSlice B 0) := isCanonical_iff.mpr
      ⟨init_mem_lastSlice hcan.zero_mem rfl,
        fun v hv i ↦ by simpa [snocVec] using hcan.nonneg (mem_lastSlice.mp hv) i.castSucc⟩
    have hA1_ne : (lastSlice A 1).Nonempty := ⟨_, init_mem_lastSlice h1A rfl⟩
    obtain ⟨As', Bs', hA1_pi, hB0_pi, hpi', hAs'_pos, _⟩ :=
      box_tiling_eq_piFinset hn' (Finset.card_pos.mpr hA1_ne)
        ((mem_tilings (Finset.card_pos.mpr hA1_ne)).mpr ⟨hbase_T, hbase_can, rfl⟩)
    have hbase_inter : ∀ {u v : Fin d → ℤ},
        lastSlice A 1 + {u} ⊆ box n' → lastSlice B 0 + {v} ⊆ box n' →
        ((lastSlice A 1 + {u}) ∩ (lastSlice B 0 + {v})).Nonempty := fun hu hv ↦ by
      rw [hA1_pi] at hu ⊢; rw [hB0_pi] at hv ⊢
      exact Finset.card_pos.mp
        (by rw [card_inter_piFinset_add_singleton_eq_one hn' hpi' hAs'_pos hu hv]; omega)
    have hslice_dichot : ∀ z : ℕ, 1 ≤ z → z ≤ m →
        (lastSlice A (z : ℤ) = ∅ ∨ lastSlice A (z : ℤ) = lastSlice A 1) ∧
        (lastSlice B ((z : ℤ) - 1) = ∅ ∨ lastSlice B ((z : ℤ) - 1) = lastSlice B 0) := by
      intro z
      induction z using Nat.strong_induction_on with
      | ind z ih =>
        intro hz1 hzm
        rcases eq_or_lt_of_le hz1 with rfl | hz2
        · exact ⟨Or.inr rfl, Or.inr (by norm_num)⟩
        · by_cases hmid : ∃ k : ℕ, 2 ≤ k ∧ k < z ∧
              lastSlice A (k : ℤ) = lastSlice A 1 ∧
              lastSlice B ((z : ℤ) - (k : ℤ)) = lastSlice B 0
          · obtain ⟨k, hk2, hkz, hAk, hBk⟩ := hmid
            have hcov : lastSlice A (k : ℤ) + lastSlice B ((z : ℤ) - (k : ℤ)) = box n' := by
              rw [hAk, hBk, hbase_T.add_eq]
            refine ⟨Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_),
              Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_)⟩
            · obtain ⟨u', hu', v', hv', heq⟩ := Finset.mem_add.mp
                (hcov.symm ▸ hslice_sub (Finset.add_mem_add hu hbase_can.zero_mem))
              exact hslice_disj (z := (z : ℤ)) (by omega) hu' hv' hu
                (by simpa using hbase_can.zero_mem) heq
            · obtain ⟨a₁, ha₁⟩ := hA1_ne
              obtain ⟨u', hu', v', hv', heq⟩ := Finset.mem_add.mp
                (hcov.symm ▸ hslice_sub (Finset.add_mem_add ha₁ hv))
              exact hslice_disj (z := (z : ℤ)) (by omega) hu' hv' ha₁ hv heq
          · have hcover2 : ∀ x ∈ box n',
                x ∈ lastSlice A (z : ℤ) + lastSlice B 0 ∨
                x ∈ lastSlice A 1 + lastSlice B ((z : ℤ) - 1) := fun x hx ↦ by
              have hz_int : (z : ℤ) ∈ interval m := mem_interval.mpr ⟨by omega, by omega⟩
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
                (hT.add_eq.symm ▸ snocVec_mem_box.mpr ⟨hx, hz_int⟩)
              have := (hA_bd ha).1; have := (hB_bd hb).1
              have : a (Fin.last d) + b (Fin.last d) = (z : ℤ) := by
                simpa [snocVec] using congr_fun hab (Fin.last d)
              have hinit : Fin.init a + Fin.init b = x :=
                funext fun j ↦ by simpa [snocVec, Fin.init] using congr_fun hab j.castSucc
              by_cases hkz : a (Fin.last d) = (z : ℤ)
              · exact Or.inl (Finset.mem_add.mpr ⟨_, init_mem_lastSlice ha hkz,
                  _, init_mem_lastSlice hb (by omega), hinit⟩)
              · by_cases hk1 : a (Fin.last d) = 1
                · exact Or.inr (Finset.mem_add.mpr ⟨_, init_mem_lastSlice ha hk1,
                    _, init_mem_lastSlice hb (by omega), hinit⟩)
                · exfalso
                  set k := (a (Fin.last d)).toNat
                  have hk : (k : ℤ) = a (Fin.last d) := Int.toNat_of_nonneg (by omega)
                  have hAk := (ih k (by omega) (by omega) (by omega)).1
                  have hBk := (ih (z - k + 1) (by omega) (by omega) (by omega)).2
                  rw [show ((z - k + 1 : ℕ) : ℤ) - 1 = (z : ℤ) - (k : ℤ) by omega] at hBk
                  exact hmid ⟨k, by omega, by omega,
                    hAk.resolve_left (Finset.nonempty_iff_ne_empty.mp
                      ⟨_, init_mem_lastSlice ha hk.symm⟩),
                    hBk.resolve_left (Finset.nonempty_iff_ne_empty.mp
                      ⟨_, init_mem_lastSlice hb (by omega)⟩)⟩
            by_cases hAz : (lastSlice A (z : ℤ)).Nonempty
            · obtain ⟨v, hv⟩ := hAz
              have hBz_emp : lastSlice B ((z : ℤ) - 1) = ∅ :=
                Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
                  obtain ⟨y, hy⟩ := hbase_inter (u := u) (v := v)
                    (fun x hx ↦ by
                      simpa [sub_add_cancel] using hslice_sub
                        (Finset.add_mem_add (mem_add_singleton.mp hx) hu))
                    (fun x hx ↦ by
                      simpa [add_comm, sub_add_cancel] using hslice_sub
                        (Finset.add_mem_add hv (mem_add_singleton.mp hx)))
                  obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
                  exact hslice_disj (z := (z : ℤ)) (k₁ := 1) (k₂ := (z : ℤ)) (by omega)
                    (mem_add_singleton.mp hyA) hu hv (by simpa using mem_add_singleton.mp hyB)
                    (funext fun i ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
              have hTz := hslice_valid (z := (z : ℤ)) (w := 0) fun x hx ↦
                (hcover2 x hx).resolve_right (by rw [hBz_emp, Finset.add_empty]; simp)
              exact ⟨Or.inr (hTz.left_unique_pi hbase_can.nonempty hbase_T), Or.inl hBz_emp⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hAz
              have hTz := hslice_valid (z := 1) (w := (z : ℤ) - 1) fun x hx ↦
                (hcover2 x hx).resolve_left (by rw [hAz, Finset.empty_add]; simp)
              exact ⟨Or.inl hAz, Or.inr (hTz.right_unique_pi hA1_ne hbase_T)⟩
    set A_last : Finset ℤ := A.image fun a ↦ a (Fin.last d)
    set B_last : Finset ℤ := B.image fun b ↦ b (Fin.last d)
    have hA_eq : A = Fintype.piFinset (Fin.snoc (α := fun _ ↦ Finset ℤ) As' A_last) :=
      eq_piFinset_snoc_of_lastSlice fun z hz ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        have := hA_bd ha; set k := (a (Fin.last d)).toNat
        have hk : (k : ℤ) = a (Fin.last d) := Int.toNat_of_nonneg (by omega)
        rw [← hk, ← hA1_pi]
        exact (hslice_dichot k (by omega) (by omega)).1.resolve_left
          (Finset.nonempty_iff_ne_empty.mp ⟨_, init_mem_lastSlice ha hk.symm⟩)
    have hB_eq : B = Fintype.piFinset (Fin.snoc (α := fun _ ↦ Finset ℤ) Bs' B_last) :=
      eq_piFinset_snoc_of_lastSlice fun w hw ↦ by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
        have := hB_bd hb; set k := (b (Fin.last d) + 1).toNat
        have hk : (k : ℤ) - 1 = b (Fin.last d) := by omega
        rw [← hk, ← hB0_pi]
        exact (hslice_dichot k (by omega) (by omega)).2.resolve_left
          (Finset.nonempty_iff_ne_empty.mp ⟨_, init_mem_lastSlice hb hk.symm⟩)
    have hAlast_pos : 0 < A_last.card :=
      Finset.card_pos.mpr ⟨1, Finset.mem_image.mpr ⟨fun _ ↦ 1, h1A, rfl⟩⟩
    have hlast_T : IsValidTiling A_last B_last (interval m) := isValidTiling_iff.mpr ⟨by
      ext t; constructor
      · intro ht
        obtain ⟨_, hz, _, hw, rfl⟩ := Finset.mem_add.mp ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
        exact mem_interval.mpr (mem_box.mp (hT.add_mem ha hb) (Fin.last d))
      · intro ht
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
          (hT.add_eq.symm ▸ snocVec_mem_box.mpr ⟨const_one_mem_box hn', ht⟩)
        exact Finset.mem_add.mpr ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb,
          by simpa [snocVec] using congr_fun hab (Fin.last d)⟩, by
      have hcard := hT.card_eq
      rw [card_box, Fin.prod_univ_castSucc,
        show (∏ i : Fin d, n i.castSucc) = (box n').card from (card_box n').symm,
        hA_eq, hB_eq, Fintype.card_piFinset, Fintype.card_piFinset,
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc] at hcard
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hcard
      rw [← Fintype.card_piFinset, ← Fintype.card_piFinset, ← hA1_pi, ← hB0_pi] at hcard
      rw [card_interval]
      exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr (box_nonempty hn')) (by
        calc (box n').card * m
            = (lastSlice A 1).card * (lastSlice B 0).card * (A_last.card * B_last.card) := by
                rw [hcard]; ring
          _ = (box n').card * (A_last.card * B_last.card) := by rw [← hbase_T.card_eq])⟩
    have hlast_mem : (A_last, B_last) ∈ tilings A_last.card (interval m) :=
      (mem_tilings hAlast_pos).mpr ⟨hlast_T, isCanonical_iff.mpr
        ⟨Finset.mem_image.mpr ⟨0, hcan.zero_mem, rfl⟩, fun w hw ↦ by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw; exact hcan.nonneg hb (Fin.last d)⟩, rfl⟩
    refine ⟨Fin.snoc (α := fun _ ↦ Finset ℤ) As' A_last,
      Fin.snoc (α := fun _ ↦ Finset ℤ) Bs' B_last, hA_eq, hB_eq,
      fun i ↦ Fin.lastCases (by simpa [m] using hlast_mem)
        (fun j ↦ by simpa [n', Fin.init] using hpi' j) i,
      fun i ↦ Fin.lastCases (by simpa using hAlast_pos) (fun j ↦ by simpa using hAs'_pos j) i,
      by rw [← Fintype.card_piFinset, ← hA_eq, hAcard]⟩

/-- Membership characterization for $\mathcal{T}((\alpha_1, \dots, \alpha_d), [n_1] \times \cdots
\times [n_d])$. -/
theorem mem_projTilings_box {d : ℕ} (hd : 0 < d) {α n : Fin d → ℕ}
    (hα : ∀ i, 0 < α i) (hn : ∀ i, 0 < n i) {A B : Finset (Fin d → ℤ)} :
    (A, B) ∈ projTilings α (box n) ↔
      ∃ (As Bs : Fin d → Finset ℤ),
        A = Fintype.piFinset As ∧
        B = Fintype.piFinset Bs ∧
        ∀ i, (As i, Bs i) ∈ tilings (α i) (interval (n i)) := by
  rw [mem_projTilings hd hα]
  constructor
  · rintro ⟨hT, hcan, hproj⟩
    have hAne : A.Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
      have hi := hproj ⟨0, hd⟩; rw [hemp, Finset.image_empty, Finset.card_empty] at hi
      exact (hα ⟨0, hd⟩).ne hi
    obtain ⟨As, Bs, hA, hB, hpi, hAs_pos, _⟩ := box_tiling_eq_piFinset hn
      (Finset.card_pos.mpr hAne) ((mem_tilings (Finset.card_pos.mpr hAne)).mpr ⟨hT, hcan, rfl⟩)
    refine ⟨As, Bs, hA, hB, fun i ↦ ?_⟩
    have hc : (As i).card = α i := by
      have hi := hproj i
      rwa [hA, image_eval_piFinset (fun j ↦ Finset.card_pos.mp (hAs_pos j)) i] at hi
    rw [← hc]; exact hpi i
  · rintro ⟨As, Bs, rfl, rfl, hpi⟩
    have hAs_ne : ∀ i, (As i).Nonempty := fun i ↦
      Finset.card_pos.mp (by rw [((mem_tilings (hα i)).mp (hpi i)).2.2]; exact hα i)
    refine ⟨isValidTiling_iff.mpr ⟨?_, ?_⟩, isCanonical_iff.mpr ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · rw [piFinset_add, box_def]; congr 1
      exact funext fun i ↦ ((mem_tilings (hα i)).mp (hpi i)).1.add_eq
    · rw [card_box, Fintype.card_piFinset, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        have hc := ((mem_tilings (hα i)).mp (hpi i)).1.card_eq; rwa [card_interval] at hc
    · exact Fintype.mem_piFinset.mpr fun i ↦ ((mem_tilings (hα i)).mp (hpi i)).2.1.zero_mem
    · exact fun b hb i ↦
        ((mem_tilings (hα i)).mp (hpi i)).2.1.nonneg (Fintype.mem_piFinset.mp hb i)
    · rw [image_eval_piFinset hAs_ne i]; exact ((mem_tilings (hα i)).mp (hpi i)).2.2

/-- Exact cardinality formula for $\mathcal{T}((\alpha_1, \dots, \alpha_d), [n_1] \times \cdots
\times [n_d])$. -/
theorem card_projTilings_box {d : ℕ} (hd : 0 < d) {α n : Fin d → ℕ}
    (hα : ∀ i, 0 < α i) (hn : ∀ i, 0 < n i) :
    (projTilings α (box n)).card = ∏ i, (tilings (α i) (interval (n i))).card := by
  classical
  let dom := Fintype.piFinset fun i ↦ tilings (α i) (interval (n i))
  let f : (Fin d → Finset ℤ × Finset ℤ) → Finset (Fin d → ℤ) × Finset (Fin d → ℤ) :=
    fun p ↦ (Fintype.piFinset fun i ↦ (p i).1, Fintype.piFinset fun i ↦ (p i).2)
  have himg : dom.image f = projTilings α (box n) := by
    ext ⟨A, B⟩; rw [Finset.mem_image, mem_projTilings_box hd hα hn]
    constructor
    · rintro ⟨p, hp, hfp⟩
      exact ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, (congrArg Prod.fst hfp).symm,
        (congrArg Prod.snd hfp).symm, Fintype.mem_piFinset.mp hp⟩
    · rintro ⟨As, Bs, rfl, rfl, hpi⟩
      exact ⟨fun i ↦ (As i, Bs i), Fintype.mem_piFinset.mpr hpi, rfl⟩
  have hinj : Set.InjOn f (dom : Set (Fin d → Finset ℤ × Finset ℤ)) := fun p hp q hq hfpq ↦ by
    have hne : ∀ {r : Fin d → Finset ℤ × Finset ℤ}, r ∈ (dom : Set _) →
        (∀ i, (r i).1.Nonempty) ∧ (∀ i, (r i).2.Nonempty) := fun hr ↦
      have hr' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hr)
      ⟨fun i ↦ Finset.card_pos.mp (by rw [((mem_tilings (hα i)).mp (hr' i)).2.2]; exact hα i),
       fun i ↦ ((mem_tilings (hα i)).mp (hr' i)).2.1.nonempty⟩
    funext i
    refine Prod.ext ?_ ?_
    · have hA : Fintype.piFinset (fun j ↦ (p j).1) = Fintype.piFinset (fun j ↦ (q j).1) :=
        congrArg Prod.fst hfpq
      have := congrArg (fun S : Finset (Fin d → ℤ) ↦ S.image fun v ↦ v i) hA
      simpa [image_eval_piFinset (hne hp).1 i, image_eval_piFinset (hne hq).1 i] using this
    · have hB : Fintype.piFinset (fun j ↦ (p j).2) = Fintype.piFinset (fun j ↦ (q j).2) :=
        congrArg Prod.snd hfpq
      have := congrArg (fun S : Finset (Fin d → ℤ) ↦ S.image fun v ↦ v i) hB
      simpa [image_eval_piFinset (hne hp).2 i, image_eval_piFinset (hne hq).2 i] using this
  rw [← himg, Finset.card_image_of_injOn hinj, Fintype.card_piFinset]

/-- $d$-dimensional overlap property for $\mathcal{T}((\alpha_1, \dots, \alpha_d), [n_1] \times
\cdots \times [n_d])$. -/
theorem overlap_of_mem_projTilings_box {d : ℕ} (hd : 0 < d) {α n : Fin d → ℕ}
    (hα : ∀ i, 0 < α i) (hn : ∀ i, 0 < n i) {A B : Finset (Fin d → ℤ)}
    (hp : (A, B) ∈ projTilings α (box n)) (m : Fin d → ℤ) :
    (A ∩ (B + {m})).card = 1 ∨ (box n ∩ (B + {m})).card < (B + {m}).card := by
  obtain ⟨As, Bs, rfl, rfl, hpi⟩ := (mem_projTilings_box hd hα hn).mp hp
  have hc : ∀ i, (As i).card = α i := fun i ↦ ((mem_tilings (hα i)).mp (hpi i)).2.2
  exact overlap_piFinset hn (fun i ↦ by rw [hc i]; exact hpi i) (fun i ↦ by rw [hc i]; exact hα i) m

/-- Lemma: exact cardinality formula, Cartesian-product characterization, and
$d$-dimensional overlap property for $\mathcal{T}((\alpha_1, \dots, \alpha_d), [n_1] \times
\cdots \times [n_d])$. -/
theorem lemma_dDim {d : ℕ} (hd : 0 < d) {α n : Fin d → ℕ}
    (hα : ∀ i, 0 < α i) (hn : ∀ i, 0 < n i) :
    (projTilings α (box n)).card = ∏ i, (tilings (α i) (interval (n i))).card ∧
    (∀ A B, (A, B) ∈ projTilings α (box n) ↔
      ∃ (As Bs : Fin d → Finset ℤ),
        A = Fintype.piFinset As ∧ B = Fintype.piFinset Bs ∧
        ∀ i, (As i, Bs i) ∈ tilings (α i) (interval (n i))) ∧
    (∀ A B, (A, B) ∈ projTilings α (box n) → ∀ m : Fin d → ℤ,
      (A ∩ (B + {m})).card = 1 ∨ (box n ∩ (B + {m})).card < (B + {m}).card) :=
  ⟨card_projTilings_box hd hα hn, fun _ _ ↦ mem_projTilings_box hd hα hn,
   fun _ _ hp m ↦ overlap_of_mem_projTilings_box hd hα hn hp m⟩

/-! ### 3. Mixed-Radix Flattening and Lemma  -/

/-- Mixed-radix stride weight $w_i = \prod_{j < i} x_j$ for flattening $[x_1] \times \cdots \times
[x_d]$ onto $[\prod_i x_i]$. -/
def radixWeight {d : ℕ} (x : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1), x j

lemma radixWeight_def {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    radixWeight x i = ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1), x j := by
  unfold radixWeight; rfl

/-- Mixed-radix flattening of translation vectors $b \in \mathbb{Z}^d$ into $\mathbb{Z}$. -/
def flattenShift {d : ℕ} (x : Fin d → ℕ) (b : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, b i * (radixWeight x i : ℤ)

lemma flattenShift_def {d : ℕ} (x : Fin d → ℕ) (b : Fin d → ℤ) :
    flattenShift x b = ∑ i : Fin d, b i * (radixWeight x i : ℤ) := by
  unfold flattenShift; rfl

/-- Mixed-radix flattening of box points $y \in [x_1] \times \cdots \times [x_d]$ into
$[\prod_i x_i]$. -/
def flattenPt {d : ℕ} (x : Fin d → ℕ) (y : Fin d → ℤ) : ℤ :=
  1 + flattenShift x fun i ↦ y i - 1

lemma flattenPt_def {d : ℕ} (x : Fin d → ℕ) (y : Fin d → ℤ) :
    flattenPt x y = 1 + flattenShift x fun i ↦ y i - 1 := by
  unfold flattenPt; rfl

private lemma flattenShift_succ {d : ℕ} (x : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ) :
    flattenShift x b = flattenShift (Fin.init x) (Fin.init b) +
      b (Fin.last d) * ((∏ j : Fin d, Fin.init x j : ℕ) : ℤ) := by
  have hcast : ∀ j : Fin d, radixWeight x j.castSucc = radixWeight (Fin.init x) j := fun j ↦ by
    unfold radixWeight
    have hflt : Finset.univ.filter (fun k : Fin (d + 1) ↦ k.1 < j.castSucc.1) =
        (Finset.univ.filter (fun k : Fin d ↦ k.1 < j.1)).image Fin.castSucc := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.val_castSucc]
      exact ⟨fun hk ↦ ⟨⟨k.1, lt_trans hk j.2⟩, hk, Fin.ext rfl⟩, fun ⟨_, hk', hk⟩ ↦ hk ▸ hk'⟩
    rw [hflt, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective d h)]; rfl
  have hlast : radixWeight x (Fin.last d) = ∏ j : Fin d, Fin.init x j := by
    unfold radixWeight
    have hflt : Finset.univ.filter (fun k : Fin (d + 1) ↦ k.1 < (Fin.last d).1) =
        Finset.univ.image Fin.castSucc := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.val_last]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨k', hk⟩ ↦ hk ▸ k'.2⟩
    rw [hflt, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective d h)]; rfl
  rw [flattenShift_def, Fin.sum_univ_castSucc, hlast, flattenShift_def]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcast j]; rfl

private lemma flattenShift_bounds : ∀ {d : ℕ} {x : Fin d → ℕ}, (∀ i, 0 < x i) →
    ∀ {b : Fin d → ℤ}, (∀ i, 0 ≤ b i ∧ b i ≤ (x i : ℤ) - 1) →
      0 ≤ flattenShift x b ∧ flattenShift x b < ((∏ i, x i : ℕ) : ℤ)
  | 0, _, _, _, _ => by simp [flattenShift]
  | d + 1, x, hx, b, hb => by
    rw [flattenShift_succ, Fin.prod_univ_castSucc, Nat.cast_mul]
    have hih := flattenShift_bounds (x := Fin.init x) (fun j ↦ hx j.castSucc)
      (b := Fin.init b) (fun j ↦ hb j.castSucc)
    have hlast := hb (Fin.last d)
    have hP : (0 : ℤ) < ((∏ j : Fin d, Fin.init x j : ℕ) : ℤ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ hx j.castSucc)
    change 0 ≤ _ ∧ _ < ((∏ j : Fin d, Fin.init x j : ℕ) : ℤ) * (x (Fin.last d) : ℤ)
    exact ⟨by nlinarith, by nlinarith⟩

private lemma flattenShift_injOn : ∀ {d : ℕ} {x : Fin d → ℕ}, (∀ i, 0 < x i) →
    ∀ {u v : Fin d → ℤ},
      (∀ i, 0 ≤ u i ∧ u i ≤ (x i : ℤ) - 1) → (∀ i, 0 ≤ v i ∧ v i ≤ (x i : ℤ) - 1) →
      flattenShift x u = flattenShift x v → u = v
  | 0, _, _, u, v, _, _, _ => Subsingleton.elim u v
  | d + 1, x, hx, u, v, hu, hv, heq => by
    rw [flattenShift_succ, flattenShift_succ] at heq
    have hu' := flattenShift_bounds (x := Fin.init x) (fun j ↦ hx j.castSucc)
      (b := Fin.init u) (fun j ↦ hu j.castSucc)
    have hv' := flattenShift_bounds (x := Fin.init x) (fun j ↦ hx j.castSucc)
      (b := Fin.init v) (fun j ↦ hv j.castSucc)
    have hlast : u (Fin.last d) = v (Fin.last d) := by
      rcases lt_trichotomy (u (Fin.last d)) (v (Fin.last d)) with _ | h | _
      · nlinarith
      · exact h
      · nlinarith
    have hinit := flattenShift_injOn (x := Fin.init x) (fun j ↦ hx j.castSucc)
      (u := Fin.init u) (v := Fin.init v) (fun j ↦ hu j.castSucc) (fun j ↦ hv j.castSucc)
      (by rw [hlast] at heq; linarith)
    rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, hinit, hlast]

private lemma flattenPt_add {d : ℕ} (x : Fin d → ℕ) (a b : Fin d → ℤ) :
    flattenPt x (a + b) = flattenPt x a + flattenShift x b := by
  simp only [flattenPt, flattenShift, Pi.add_apply]
  have hsum : ∑ i : Fin d, (a i + b i - 1) * (radixWeight x i : ℤ) =
      (∑ i : Fin d, (a i - 1) * (radixWeight x i : ℤ)) +
        ∑ i : Fin d, b i * (radixWeight x i : ℤ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma flattenPt_injOn_box {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i, 0 < x i) :
    Set.InjOn (flattenPt x) (box x : Set (Fin d → ℤ)) := fun a ha b hb heq ↦ by
  have hsh := flattenShift_injOn hx (u := fun i ↦ a i - 1) (v := fun i ↦ b i - 1)
    (fun i ↦ by have := mem_box.mp (Finset.mem_coe.mp ha) i; omega)
    (fun i ↦ by have := mem_box.mp (Finset.mem_coe.mp hb) i; omega)
    (by unfold flattenPt at heq; linarith)
  exact funext fun i ↦ by have := congr_fun hsh i; omega

private lemma image_flattenPt_box {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i, 0 < x i) :
    (box x).image (flattenPt x) = interval (∏ i, x i) :=
  Finset.eq_of_subset_of_card_le
    (fun _ hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      have hbd := flattenShift_bounds hx (b := fun i ↦ y i - 1)
        fun i ↦ by have := mem_box.mp hy i; omega
      exact mem_interval.mpr ⟨by unfold flattenPt; omega, by unfold flattenPt; omega⟩)
    (by rw [card_interval, Finset.card_image_of_injOn (flattenPt_injOn_box hx), card_box])

private lemma eq_of_image_eq_of_injOn {α β : Type*} [DecidableEq β]
    {g : α → β} {U : Set α} (hg : Set.InjOn g U) {S₁ S₂ : Finset α}
    (h₁ : (S₁ : Set α) ⊆ U) (h₂ : (S₂ : Set α) ⊆ U) (heq : S₁.image g = S₂.image g) :
    S₁ = S₂ := by
  have hsub : ∀ {A B : Finset α}, (A : Set α) ⊆ U → (B : Set α) ⊆ U →
      A.image g = B.image g → A ⊆ B := fun hA hB hAB a ha ↦ by
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem g ha)
    rwa [← hg (hB hb) (hA ha) hba]
  exact Finset.Subset.antisymm (hsub h₁ h₂ heq) (hsub h₂ h₁ heq.symm)

/-- Fixed-$\alpha$ mixed-radix flattening inequality: for any $d$-dimensional contiguous box
$C = [x_1] \times \cdots \times [x_d]$ with $x_i > 0$ and any $\alpha > 0$,
$|\mathcal{T}(\alpha, C)| \le |\mathcal{T}(\alpha, [\prod_i x_i])|$. -/
theorem card_tilings_box_le_interval {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i, 0 < x i)
    {α : ℕ} (hα : 0 < α) :
    (tilings α (box x)).card ≤ (tilings α (interval (∏ i, x i))).card := by
  let f : Finset (Fin d → ℤ) × Finset (Fin d → ℤ) → Finset ℤ × Finset ℤ :=
    fun p ↦ (p.1.image (flattenPt x), p.2.image (flattenShift x))
  let U_B : Set (Fin d → ℤ) := {b | ∀ i, 0 ≤ b i ∧ b i ≤ (x i : ℤ) - 1}
  have hB_sub : ∀ {A B}, (A, B) ∈ tilings α (box x) → (B : Set (Fin d → ℤ)) ⊆ U_B :=
    fun hp b hb i ↦ by
      obtain ⟨hT, hcan, _⟩ := (mem_tilings hα).mp hp
      have hmem := mem_box.mp (hT.add_mem (const_one_mem_fst_of_mem_tilings_box hx hα hp) hb) i
      simp only [Pi.add_apply] at hmem; exact ⟨hcan.nonneg hb i, by omega⟩
  have hsh_inj : Set.InjOn (flattenShift x) U_B := fun _ hu _ hv ↦ flattenShift_injOn hx hu hv
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · rintro ⟨A, B⟩ hp
    have hp' : (A, B) ∈ tilings α (box x) := Finset.mem_coe.mp hp
    obtain ⟨hT, hcan, hAcard⟩ := (mem_tilings hα).mp hp'
    have hA_inj := (flattenPt_injOn_box hx).mono (Finset.coe_subset.mpr (subset_of_mem_tilings hp'))
    have hB_inj := hsh_inj.mono (hB_sub hp')
    refine Finset.mem_coe.mpr ((mem_tilings hα).mpr
      ⟨isValidTiling_iff.mpr ⟨?_, ?_⟩, isCanonical_iff.mpr ⟨?_, ?_⟩, ?_⟩)
    · have hadd : A.image (flattenPt x) + B.image (flattenShift x) =
          (A + B).image (flattenPt x) := by
        ext z; simp only [Finset.mem_add, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, flattenPt_add x a b⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (flattenPt_add x a b).symm⟩
      dsimp only [f]; rw [hadd, hT.add_eq, image_flattenPt_box hx]
    · dsimp only [f]
      rw [card_interval, Finset.card_image_of_injOn hA_inj, Finset.card_image_of_injOn hB_inj,
        ← hT.card_eq, card_box]
    · exact Finset.mem_image.mpr ⟨0, hcan.zero_mem, by simp [flattenShift]⟩
    · intro w hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      exact (flattenShift_bounds hx (hB_sub hp' hb)).1
    · dsimp only [f]; rw [Finset.card_image_of_injOn hA_inj, hAcard]
  · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hfeq
    have hp₁' : (A₁, B₁) ∈ tilings α (box x) := Finset.mem_coe.mp hp₁
    have hp₂' : (A₂, B₂) ∈ tilings α (box x) := Finset.mem_coe.mp hp₂
    exact Prod.ext
      (eq_of_image_eq_of_injOn (flattenPt_injOn_box hx)
        (Finset.coe_subset.mpr (subset_of_mem_tilings hp₁'))
        (Finset.coe_subset.mpr (subset_of_mem_tilings hp₂')) (congrArg Prod.fst hfeq))
      (eq_of_image_eq_of_injOn hsh_inj (hB_sub hp₁') (hB_sub hp₂') (congrArg Prod.snd hfeq))

/-- Lemma: for any contiguous box $C = [x_1] \times \cdots \times [x_d]$ with
$x_i > 0$ and $n = |C| = \prod_i x_i$,
$\max_{1 \le \alpha \le n} |\mathcal{T}(\alpha, C)| \le
\max_{1 \le \alpha \le n} |\mathcal{T}(\alpha, [n])|$. -/
theorem lemma_dcount {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i, 0 < x i) :
    (Finset.Icc 1 (∏ i, x i)).sup (fun α ↦ (tilings α (box x)).card) ≤
      (Finset.Icc 1 (∏ i, x i)).sup (fun α ↦ (tilings α (interval (∏ i, x i))).card) :=
  Finset.sup_le fun α hα ↦
    (card_tilings_box_le_interval hx (by have := (Finset.mem_Icc.mp hα).1; omega)).trans
      (Finset.le_sup (f := fun α ↦ (tilings α (interval (∏ i, x i))).card) hα)

/-! ### 4. Strict Inequality Witness -/

private lemma eq_of_mem_tilings_interval_one_or_self {α n : ℕ} (hα : 0 < α)
    (hcase : α = 1 ∨ α = n) {p₁ p₂ : Finset ℤ × Finset ℤ}
    (hp₁ : p₁ ∈ tilings α (interval n)) (hp₂ : p₂ ∈ tilings α (interval n)) : p₁ = p₂ := by
  rcases p₁ with ⟨A₁, B₁⟩; rcases p₂ with ⟨A₂, B₂⟩
  obtain ⟨hT₁, _, hc₁⟩ := (mem_tilings hα).mp hp₁
  obtain ⟨hT₂, _, hc₂⟩ := (mem_tilings hα).mp hp₂
  have hAeq : A₁ = A₂ := by
    rcases hcase with rfl | rfl
    · obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hc₁
      obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp hc₂
      have h1 := Finset.mem_singleton.mp (ha₁ ▸ one_mem_fst_of_mem_tilings_interval hp₁)
      have h2 := Finset.mem_singleton.mp (ha₂ ▸ one_mem_fst_of_mem_tilings_interval hp₂)
      rw [ha₁, ha₂, ← h1, ← h2]
    · have h1 := Finset.eq_of_subset_of_card_le (subset_of_mem_tilings hp₁)
        (by rw [card_interval, hc₁])
      have h2 := Finset.eq_of_subset_of_card_le (subset_of_mem_tilings hp₂)
        (by rw [card_interval, hc₂])
      exact h1.trans h2.symm
  subst hAeq
  exact Prod.ext rfl (hT₁.right_unique_int (Finset.card_pos.mp (hc₁.symm ▸ hα)) hT₂)

/-- Every fixed-size tiling set $\mathcal{T}(\alpha, [3] \times [2])$ has cardinality at most
$1$. -/
lemma card_tilings_box_three_two_le_one (α : ℕ) :
    (tilings α (box (![3, 2] : Fin 2 → ℕ))).card ≤ 1 := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp
  · rw [Finset.card_le_one]
    rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂
    have hx : ∀ i : Fin 2, 0 < (![3, 2] : Fin 2 → ℕ) i := by decide
    obtain ⟨As₁, Bs₁, rfl, rfl, hpi₁, hpos₁, hprod₁⟩ := box_tiling_eq_piFinset hx hα hp₁
    obtain ⟨As₂, Bs₂, rfl, rfl, hpi₂, hpos₂, hprod₂⟩ := box_tiling_eq_piFinset hx hα hp₂
    have hdvd : ∀ (As Bs : Fin 2 → Finset ℤ),
        (∀ i, (As i, Bs i) ∈ tilings (As i).card (interval ((![3, 2] : Fin 2 → ℕ) i))) →
        (∀ i, 0 < (As i).card) →
        ((As 0).card = 1 ∨ (As 0).card = 3) ∧ ((As 1).card = 1 ∨ (As 1).card = 2) :=
      fun As Bs hpi hpos ↦ by
        have h0 := ((mem_tilings (hpos 0)).mp (hpi 0)).1.card_dvd
        have h1 := ((mem_tilings (hpos 1)).mp (hpi 1)).1.card_dvd
        rw [card_interval] at h0 h1
        exact ⟨Nat.prime_three.eq_one_or_self_of_dvd _ h0,
          Nat.prime_two.eq_one_or_self_of_dvd _ h1⟩
    obtain ⟨h10, h11⟩ := hdvd As₁ Bs₁ hpi₁ hpos₁
    obtain ⟨h20, h21⟩ := hdvd As₂ Bs₂ hpi₂ hpos₂
    rw [Fin.prod_univ_two] at hprod₁ hprod₂
    have hceqs : (As₁ 0).card = (As₂ 0).card ∧ (As₁ 1).card = (As₂ 1).card := by
      rcases h10 with h | h <;> rcases h11 with h' | h' <;>
        rcases h20 with h'' | h'' <;> rcases h21 with h''' | h''' <;>
        (rw [h, h'] at hprod₁; rw [h'', h'''] at hprod₂; rw [h, h', h'', h'''];
          exact ⟨by omega, by omega⟩)
    have hpair : ∀ i : Fin 2, (As₁ i, Bs₁ i) = (As₂ i, Bs₂ i) := fun i ↦ by
      fin_cases i
      · exact eq_of_mem_tilings_interval_one_or_self (hpos₁ 0) h10 (hpi₁ 0) (hceqs.1 ▸ hpi₂ 0)
      · exact eq_of_mem_tilings_interval_one_or_self (hpos₁ 1) h11 (hpi₁ 1) (hceqs.2 ▸ hpi₂ 1)
    rw [show As₁ = As₂ from funext fun i ↦ congrArg Prod.fst (hpair i),
      show Bs₁ = Bs₂ from funext fun i ↦ congrArg Prod.snd (hpair i)]

/-- Exact tiling count $|\mathcal{T}(2, [3] \times [2])| = 1$. -/
theorem card_tilings_two_box_three_two :
    (tilings 2 (box (![3, 2] : Fin 2 → ℕ))).card = 1 := by
  refine le_antisymm (card_tilings_box_three_two_le_one 2) ?_
  let As : Fin 2 → Finset ℤ := ![{1}, {1, 2}]
  let Bs : Fin 2 → Finset ℤ := ![{0, 1, 2}, {0}]
  have hproj : (Fintype.piFinset As, Fintype.piFinset Bs) ∈
      projTilings (![1, 2] : Fin 2 → ℕ) (box (![3, 2] : Fin 2 → ℕ)) := by
    rw [mem_projTilings_box (by decide) (by decide) (by decide)]
    refine ⟨As, Bs, rfl, rfl, fun i ↦ ?_⟩
    fin_cases i
    · change (({1} : Finset ℤ), ({0, 1, 2} : Finset ℤ)) ∈ tilings 1 (interval 3)
      rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide
    · change (({1, 2} : Finset ℤ), ({0} : Finset ℤ)) ∈ tilings 2 (interval 2)
      rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide
  obtain ⟨hT, hcan, _⟩ := (mem_projTilings (by decide) (by decide)).mp hproj
  refine Finset.card_pos.mpr ⟨(Fintype.piFinset As, Fintype.piFinset Bs),
    (mem_tilings (by decide)).mpr ⟨hT, hcan, ?_⟩⟩
  rw [Fintype.card_piFinset, Fin.prod_univ_two]; decide

/-- Exact tiling count $|\mathcal{T}(2, [6])| = 2$, witnessed by
$(\{1, 2\}, \{0, 2, 4\})$ and $(\{1, 4\}, \{0, 1, 2\})$. -/
theorem card_tilings_two_interval_six : (tilings 2 (interval 6)).card = 2 := by
  let T₁ : Finset ℤ × Finset ℤ := ({1, 2}, {0, 2, 4})
  let T₂ : Finset ℤ × Finset ℤ := ({1, 4}, {0, 1, 2})
  have hT₁ : T₁ ∈ tilings 2 (interval 6) := by
    rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide
  have hT₂ : T₂ ∈ tilings 2 (interval 6) := by
    rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide
  have hset : tilings 2 (interval 6) = {T₁, T₂} := by
    ext ⟨A, B⟩; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with h | h <;> rw [h] <;> assumption⟩
    obtain ⟨hT, hcan, hAcard⟩ := (mem_tilings (by decide)).mp hp
    obtain ⟨hAne, hBne, hmax, _, hpalB⟩ := palindromic_of_mem_tilings (by decide) (by decide) hp
    set M_A := A.max' hAne; set M_B := B.max' hBne
    have h1A := one_mem_fst_of_mem_tilings_interval hp
    have hBcard : B.card = 3 := by have hc := hT.card_eq; rw [card_interval, hAcard] at hc; omega
    have hM_A_le : M_A ≤ 6 :=
      (mem_interval.mp (subset_of_mem_tilings hp (Finset.max'_mem A hAne))).2
    have hM_A_gt : 1 < M_A := by
      by_contra hle
      have : A.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
        have := (mem_interval.mp (subset_of_mem_tilings hp hx)).1
        have := (mem_interval.mp (subset_of_mem_tilings hp hy)).1
        have := Finset.le_max' A x hx; have := Finset.le_max' A y hy; omega
      omega
    have hM_B_pos : 0 < M_B := by
      by_contra hle
      have : B.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
        have := hcan.nonneg hx; have := hcan.nonneg hy
        have := Finset.le_max' B x hx; have := Finset.le_max' B y hy; omega
      omega
    have hA_eq : A = {1, M_A} := (Finset.eq_of_subset_of_card_le (by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1A
      · exact Finset.mem_singleton.mp hx' ▸ Finset.max'_mem A hAne)
      (by rw [hAcard, Finset.card_pair (by omega)])).symm
    have hsub0M : ({0, M_B} : Finset ℤ) ⊆ B := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hcan.zero_mem
      · exact Finset.mem_singleton.mp hx' ▸ Finset.max'_mem B hBne
    have hcard_sdiff : (B \ {0, M_B}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub0M, hBcard, Finset.card_pair (by omega)]
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (B \ {0, M_B}).card)
    obtain ⟨hb₁B, hb₁_not⟩ := Finset.mem_sdiff.mp hb₁
    have hb₁_sym : M_B - b₁ ∈ B \ {0, M_B} := Finset.mem_sdiff.mpr
      ⟨(hpalB b₁).mp hb₁B, fun h ↦ hb₁_not (by
        rcases Finset.mem_insert.mp h with h0 | hM
        · simp [show b₁ = M_B by omega]
        · rw [Finset.mem_singleton] at hM; simp [show b₁ = 0 by omega])⟩
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard_sdiff
    have := Finset.mem_singleton.mp (hc ▸ hb₁)
    have := Finset.mem_singleton.mp (hc ▸ hb₁_sym)
    rcases (by omega : M_A = 2 ∨ M_A = 4) with hMA | hMA
    · left
      have hA2 : A = T₁.1 := by rw [hA_eq, hMA]
      exact Prod.ext hA2
        (hT.right_unique_int hAne (hA2.symm ▸ ((mem_tilings (by decide)).mp hT₁).1))
    · right
      have hA4 : A = T₂.1 := by rw [hA_eq, hMA]
      exact Prod.ext hA4
        (hT.right_unique_int hAne (hA4.symm ▸ ((mem_tilings (by decide)).mp hT₂).1))
  rw [hset, Finset.card_pair (by decide)]

/-- Concrete witness for Corollary  at $C = [3] \times [2]$ and $\alpha = 2$:
$|\mathcal{T}(2, [3] \times [2])| < |\mathcal{T}(2, [6])|$. -/
theorem cor_nodeq_witness :
    (tilings 2 (box (![3, 2] : Fin 2 → ℕ))).card <
      (tilings 2 (interval (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i))).card := by
  rw [show (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i) = 6 by decide,
    card_tilings_two_box_three_two, card_tilings_two_interval_six]
  omega

/-- Corollary: the inequality in Lemma  is not always an
equality; witnessed by $d = 2$ and $C = [3] \times [2]$. -/
theorem cor_nodeq :
    ∃ (d : ℕ) (x : Fin d → ℕ), 0 < d ∧ (∀ i, 0 < x i) ∧
      (Finset.Icc 1 (∏ i, x i)).sup (fun α ↦ (tilings α (box x)).card) <
        (Finset.Icc 1 (∏ i, x i)).sup (fun α ↦ (tilings α (interval (∏ i, x i))).card) := by
  refine ⟨2, ![3, 2], by decide, by decide, ?_⟩
  rw [show (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i) = 6 by decide]
  have hle : (Finset.Icc 1 6).sup (fun α ↦ (tilings α (box (![3, 2] : Fin 2 → ℕ))).card) ≤ 1 :=
    Finset.sup_le fun α _ ↦ card_tilings_box_three_two_le_one α
  have hge : 2 ≤ (Finset.Icc 1 6).sup (fun α ↦ (tilings α (interval 6)).card) := by
    rw [← card_tilings_two_interval_six]
    exact Finset.le_sup (f := fun α ↦ (tilings α (interval 6)).card) (by decide)
  omega

end Papers.arxiv_2303_06717
