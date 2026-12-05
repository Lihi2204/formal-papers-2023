module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna A. Taranenko, "Products of
   multidimensional matrices, stochastic matrices, and permanents", arXiv:2303.17278,
   https://arxiv.org/abs/2303.17278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.Hypercube.Basic
public import PaperLib.Combinatorics.OrthogonalArray.Basic
public import PaperLib.LinearAlgebra.Permanent.Polystochastic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Combinatorial Designs, Multidimensional Permutations, and Multiary Quasigroups

Formalization of the combinatorial structures from A. A. Taranenko, *Products of multidimensional
matrices, stochastic matrices, and permanents* (`arXiv:2303.17278v1`), connecting `(0, 1)`-
hypermatrices, multidimensional permutations, Latin hypercubes (reusing
`LatinSquare.IsLatinHypercube`) and their transversals, `t-(n, k, λ)` orthogonal arrays (reusing
`OrthogonalArray.IsOrthogonalArray`), and `d`-ary quasigroups (reusing `MultiaryOp.IsQuasigroup`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_17278.IsZeroOne`, `Papers.arxiv_2303_17278.IsMultidimPerm`,
  `Papers.arxiv_2303_17278.isMultidimPerm_iff_unique_one_in_line`: `(0, 1)`-hypermatrices,
  multidimensional permutations, and their line-uniqueness characterization.
* `Papers.arxiv_2303_17278.IsLatinHypercube`,
  `Papers.arxiv_2303_17278.isLatinHypercube_two_iff_isLatinSquare`,
  `Papers.arxiv_2303_17278.latinHypercubeToPerm`,
  `Papers.arxiv_2303_17278.isLatinHypercube_iff_isMultidimPerm`,
  `Papers.arxiv_2303_17278.existsUnique_latinHypercube_of_isMultidimPerm`: `d`-dimensional Latin
  hypercubes (aliasing `LatinSquare.IsLatinHypercube`), equivalence with `IsLatinSquare` for
  `d = 2`, and two-way correspondence with `(d + 1)`-dimensional permutations.
* `Papers.arxiv_2303_17278.IsTransversal`, `Papers.arxiv_2303_17278.transversals`,
  `Papers.arxiv_2303_17278.transversalsEquivPermDiagonals`,
  `Papers.arxiv_2303_17278.card_transversals_eq_permanent_nat`,
  `Papers.arxiv_2303_17278.card_transversals_eq_permanent_real`,
  `Papers.arxiv_2303_17278.exists_isTransversal_three`: transversals in Latin hypercubes,
  equality of their count with the permanent of the corresponding multidimensional permutation, and
  a non-degenerate witness.
* `Papers.arxiv_2303_17278.IsOrthogonalArray`, `Papers.arxiv_2303_17278.oaCountMatrix`,
  `Papers.arxiv_2303_17278.IsOrthogonalArray.isKStochastic`,
  `Papers.arxiv_2303_17278.isOrthogonalArray_of_isKStochastic`,
  `Papers.arxiv_2303_17278.isOrthogonalArray_iff_isKStochastic`,
  `Papers.arxiv_2303_17278.IsKStochastic.exists_orthogonalArray`,
  `Papers.arxiv_2303_17278.IsOrthogonalArray.isKStochastic_self`,
  `Papers.arxiv_2303_17278.oa_t_stochastic_counterexample`: `t-(n, k, λ)` orthogonal arrays
  (aliasing `OrthogonalArray.IsOrthogonalArray`), two-way correspondence with `(k - t)`-stochastic
  hypermatrices (and `t`-stochastic when `k = 2 * t`), and counterexample for `k ≠ 2 * t`.
* `Papers.arxiv_2303_17278.IsMultiQuasigroup`,
  `Papers.arxiv_2303_17278.isMultiQuasigroup_iff_isLatinHypercube`,
  `Papers.arxiv_2303_17278.quasigroupPerm`,
  `Papers.arxiv_2303_17278.IsMultiQuasigroup.isMultidimPerm`,
  `Papers.arxiv_2303_17278.quasigroupTransversalCount`,
  `Papers.arxiv_2303_17278.quasigroupComp`, `Papers.arxiv_2303_17278.IsMultiQuasigroup.comp`,
  `Papers.arxiv_2303_17278.quasigroupDirectProd`,
  `Papers.arxiv_2303_17278.IsMultiQuasigroup.directProd`,
  `Papers.arxiv_2303_17278.exists_isMultiQuasigroup_two`: `d`-ary quasigroups (aliasing
  `MultiaryOp.IsQuasigroup`), their graph permutations, transversal counts, composition `f · g`,
  direct product `f × g`, and a witness.
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open Hypermatrix

/-! ### `(0, 1)`-hypermatrices and multidimensional permutations -/

section MultidimPerm

/-- A hypermatrix `A` is a `(0, 1)`-hypermatrix if every entry equals `0` or `1`. -/
def IsZeroOne {d n : ℕ} {R : Type*} [Zero R] [One R] (A : Hypermatrix d (Fin n) R) : Prop :=
  ∀ α : Fin d → Fin n, A α = 0 ∨ A α = 1
theorem isZeroOne_def {d n : ℕ} {R : Type*} [Zero R] [One R] (A : Hypermatrix d (Fin n) R) :
    IsZeroOne A = ∀ α : Fin d → Fin n, A α = 0 ∨ A α = 1 := rfl
@[simp, grind =]
theorem isZeroOne_iff {d n : ℕ} {R : Type*} [Zero R] [One R] (A : Hypermatrix d (Fin n) R) :
    IsZeroOne A ↔ ∀ α : Fin d → Fin n, A α = 0 ∨ A α = 1 := Iff.rfl

/-- Every `(0, 1)`-hypermatrix over an ordered semiring with `0 ≤ 1` is entrywise nonnegative. -/
theorem IsZeroOne.isNonneg {d n : ℕ} {R : Type*} [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {A : Hypermatrix d (Fin n) R} (hA : IsZeroOne A) : A.IsNonneg :=
  (isNonneg_iff A).mpr fun α ↦ (hA α).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h, zero_le_one])

/-- A multidimensional permutation is a polystochastic `(0, 1)`-hypermatrix. -/
def IsMultidimPerm {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (A : Hypermatrix d (Fin n) R) : Prop :=
  A.IsPolystochastic ∧ IsZeroOne A
theorem isMultidimPerm_def {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (A : Hypermatrix d (Fin n) R) :
    IsMultidimPerm A = (A.IsPolystochastic ∧ IsZeroOne A) := rfl
@[simp, grind =]
theorem isMultidimPerm_iff {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (A : Hypermatrix d (Fin n) R) :
    IsMultidimPerm A ↔ A.IsPolystochastic ∧ IsZeroOne A := Iff.rfl

/-- For `1 ≤ d`, a hypermatrix `A` is a multidimensional permutation if and only if every entry
belongs to `{0, 1}` and every `1`-plane (`F.card = d - 1`) contains a unique `1`. -/
theorem isMultidimPerm_iff_unique_one_in_line {d n : ℕ} {R : Type*}
    [AddCommMonoid R] [One R] [PartialOrder R] [ZeroLEOneClass R] [NeZero (1 : R)]
    [AddLeftMono R] [AddLeftStrictMono R] (hd : 1 ≤ d) (A : Hypermatrix d (Fin n) R) :
    IsMultidimPerm A ↔
      IsZeroOne A ∧
        ∀ (F : Finset (Fin d)), F.card = d - 1 → ∀ x₀ : F → Fin n,
          ∃! α, α ∈ planeFinset F x₀ ∧ A α = 1 := by
  classical
  have h1pos : (0 : R) < 1 := lt_of_le_of_ne zero_le_one one_ne_zero.symm
  rw [isMultidimPerm_iff, isPolystochastic_iff, isKStochastic_iff]
  constructor
  · rintro ⟨⟨-, -, hsum⟩, h01⟩
    refine ⟨h01, fun F hF x₀ ↦ ?_⟩
    let S := (planeFinset F x₀).filter fun α ↦ A α = 1
    have hsumS : ∑ α ∈ S, A α = 1 := by
      rw [← hsum F hF x₀]
      exact Finset.sum_subset (Finset.filter_subset (fun α ↦ A α = 1) _) fun α hα hnotS ↦
        (h01 α).resolve_right fun h1 ↦ hnotS (Finset.mem_filter.mpr ⟨hα, h1⟩)
    have hne_empty : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun hempty ↦ one_ne_zero (by rw [hempty, Finset.sum_empty] at hsumS; exact hsumS.symm)
    obtain ⟨α₀, hα₀S⟩ := hne_empty
    rcases Finset.mem_filter.mp hα₀S with ⟨hα₀_mem, hα₀_one⟩
    refine ⟨α₀, ⟨hα₀_mem, hα₀_one⟩, fun α ⟨hα_mem, hα_one⟩ ↦ ?_⟩
    by_contra hne
    have hsub : ({α₀, α} : Finset (Fin d → Fin n)) ⊆ S := fun β hβ ↦ by
      rcases Finset.mem_insert.mp hβ with rfl | hβ'
      · exact hα₀S
      · rw [Finset.mem_singleton] at hβ'; subst hβ'; exact Finset.mem_filter.mpr ⟨hα_mem, hα_one⟩
    have hle : ∑ β ∈ ({α₀, α} : Finset (Fin d → Fin n)), A β ≤ ∑ β ∈ S, A β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ ↦ h01.isNonneg β
    rw [Finset.sum_pair (Ne.symm hne), hα₀_one, hα_one, hsumS] at hle
    exact not_lt_of_ge hle (lt_add_of_pos_right 1 h1pos)
  · rintro ⟨h01, huniq⟩
    refine ⟨⟨hd, h01.isNonneg, fun F hF x₀ ↦ ?_⟩, h01⟩
    obtain ⟨α₀, ⟨hα₀_mem, hα₀_one⟩, hα₀_uniq⟩ := huniq F hF x₀
    exact Finset.sum_eq_single α₀
      (fun α hα hne ↦ (h01 α).resolve_right fun h1 ↦ hne (hα₀_uniq α ⟨hα, h1⟩))
      (fun hnot ↦ absurd hα₀_mem hnot) ▸ hα₀_one

private theorem isMultidimPerm_comp_equiv {d n : ℕ} {R : Type*}
    [AddCommMonoid R] [One R] [PartialOrder R] [ZeroLEOneClass R]
    (A : Hypermatrix d (Fin n) R) (σ : Equiv.Perm (Fin d))
    (hA : IsMultidimPerm A) : IsMultidimPerm (fun α ↦ A (α ∘ σ)) := by
  rcases (isMultidimPerm_iff A).mp hA with ⟨hpoly, h01⟩
  have h01' : IsZeroOne (fun α ↦ A (α ∘ σ)) := fun α ↦ h01 (α ∘ σ)
  rcases (isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hpoly) with ⟨hd, -, hsum⟩
  refine (isMultidimPerm_iff _).mpr ⟨(isPolystochastic_iff _).mpr
    ((isKStochastic_iff 1 _).mpr ⟨hd, h01'.isNonneg, fun F hF x₀ ↦ ?_⟩), h01'⟩
  let F' : Finset (Fin d) := F.map σ.symm.toEmbedding
  have hF' : F'.card = d - 1 := by simp [F', hF]
  let x₀' : F' → Fin n := fun p ↦ x₀ ⟨σ p.1, by
    rcases Finset.mem_map.mp p.2 with ⟨q, hq, hqp⟩
    have hsq : σ p.1 = q := by simpa using (congrArg σ hqp).symm
    rwa [hsq]⟩
  rw [← hsum F' hF' x₀']
  refine Finset.sum_bij (fun α _ ↦ α ∘ σ) (fun α hα ↦ ?_) (fun α₁ _ α₂ _ h ↦ ?_)
    (fun β hβ ↦ ?_) (fun _ _ ↦ rfl)
  · refine mem_planeFinset_iff.mpr fun p ↦ ?_
    rcases Finset.mem_map.mp p.2 with ⟨q, hq, hqp⟩
    have hq' := (mem_planeFinset_iff.mp hα) ⟨q, hq⟩
    have hpq : σ p.1 = q := by simpa using (congrArg σ hqp).symm
    simp only [Function.comp_apply, x₀', hpq, hq']
  · funext k; simpa using congrFun h (σ.symm k)
  · refine ⟨β ∘ σ.symm, mem_planeFinset_iff.mpr fun q ↦ ?_, funext fun k ↦ by simp⟩
    simpa [x₀'] using (mem_planeFinset_iff.mp hβ) ⟨σ.symm q.1, Finset.mem_map_of_mem _ q.2⟩

end MultidimPerm

/-! ### `d`-dimensional Latin hypercubes and correspondence with permutations -/

section LatinHypercube

/-- A `d`-dimensional hypermatrix `Q` of order `n` is a *Latin hypercube* if varying any single
coordinate while fixing the remaining `d - 1` coordinates yields a bijection on `Fin n`.
Reuses `LatinSquare.IsLatinHypercube`. -/
abbrev IsLatinHypercube {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) : Prop :=
  LatinSquare.IsLatinHypercube Q

theorem isLatinHypercube_def {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    IsLatinHypercube Q =
      ∀ (k : Fin d) (α : Fin d → Fin n),
        Function.Bijective (fun x : Fin n ↦ Q (Function.update α k x)) :=
  LatinSquare.isLatinHypercube_def Q

theorem isLatinHypercube_iff {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    IsLatinHypercube Q ↔
      ∀ (k : Fin d) (α : Fin d → Fin n),
        Function.Bijective (fun x : Fin n ↦ Q (Function.update α k x)) :=
  LatinSquare.isLatinHypercube_iff

/-- A `2`-dimensional Latin hypercube is equivalent to a Latin square. -/
theorem isLatinHypercube_two_iff_isLatinSquare {n : ℕ} (Q : Hypermatrix 2 (Fin n) (Fin n)) :
    IsLatinHypercube Q ↔ IsLatinSquare (fun i j : Fin n ↦ Q ![i, j]) :=
  LatinSquare.isLatinHypercube_finTwo_iff

/-- The `(d + 1)`-dimensional `(0, 1)`-hypermatrix `M(Q)` associated with `Q`, having `1` at
`(α₁, …, α_d, α_{d+1})` iff `Q(α₁, …, α_d) = α_{d+1}`. -/
def latinHypercubeToPerm {d n : ℕ} {R : Type*} [Zero R] [One R]
    (Q : Hypermatrix d (Fin n) (Fin n)) : Hypermatrix (d + 1) (Fin n) R :=
  fun β ↦ if Q (Fin.init β) = β (Fin.last d) then 1 else 0

theorem latinHypercubeToPerm_def {d n : ℕ} {R : Type*} [Zero R] [One R]
    (Q : Hypermatrix d (Fin n) (Fin n)) :
    (latinHypercubeToPerm (R := R) Q) =
      fun β ↦ if Q (Fin.init β) = β (Fin.last d) then 1 else 0 := rfl

@[simp, grind =]
theorem latinHypercubeToPerm_apply {d n : ℕ} {R : Type*} [Zero R] [One R]
    (Q : Hypermatrix d (Fin n) (Fin n)) (β : Fin (d + 1) → Fin n) :
    (latinHypercubeToPerm (R := R) Q) β =
      if Q (Fin.init β) = β (Fin.last d) then 1 else 0 := rfl

theorem isZeroOne_latinHypercubeToPerm {d n : ℕ} {R : Type*} [Zero R] [One R]
    (Q : Hypermatrix d (Fin n) (Fin n)) :
    IsZeroOne (latinHypercubeToPerm (R := R) Q) := by
  intro β; dsimp [latinHypercubeToPerm]; split_ifs <;> simp

private lemma exists_unique_not_mem_of_card_eq_sub_one {m : ℕ} {F : Finset (Fin (m + 1))}
    (hF : F.card = m) : ∃ j₀ : Fin (m + 1), j₀ ∉ F ∧ F = Finset.univ.erase j₀ := by
  have hlt : F.card < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [hF, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j₀, -, hj₀⟩ := Finset.not_subset.mp fun hsub ↦
    Nat.not_lt_of_ge (Finset.card_le_card hsub) hlt
  refine ⟨j₀, hj₀, Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_⟩
  · exact Finset.mem_erase.mpr ⟨fun heq ↦ hj₀ (heq ▸ hj), Finset.mem_univ j⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin, hF]
    simp

/-- For `1 ≤ n`, a hypermatrix `Q` of dimension `d` and order `n` is a Latin hypercube if and only
if `latinHypercubeToPerm Q` is a `(d + 1)`-dimensional permutation. -/
theorem isLatinHypercube_iff_isMultidimPerm {d n : ℕ} (hn : 1 ≤ n)
    (Q : Hypermatrix d (Fin n) (Fin n)) :
    IsLatinHypercube Q ↔ IsMultidimPerm (latinHypercubeToPerm (R := ℝ) Q) := by
  rw [isMultidimPerm_iff_unique_one_in_line (Nat.succ_pos d), isLatinHypercube_iff]
  simp only [isZeroOne_latinHypercubeToPerm, true_and, latinHypercubeToPerm_apply,
    ite_eq_left_iff, zero_ne_one, imp_false, Classical.not_not]
  constructor
  · intro hQ F hF x₀
    obtain ⟨j₀, hj₀, hF_eq⟩ := exists_unique_not_mem_of_card_eq_sub_one (by simpa using hF)
    refine Fin.lastCases ?_ (fun k ↦ ?_) j₀ hj₀ hF_eq
    · intro hj₀ hF_eq
      have hcast_mem : ∀ i : Fin d, i.castSucc ∈ F := fun i ↦ by
        rw [hF_eq]; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩
      let α : Fin d → Fin n := fun i ↦ x₀ ⟨i.castSucc, hcast_mem i⟩
      refine ⟨(Fin.snoc α (Q α) : Fin (d + 1) → Fin n),
        ⟨mem_planeFinset_iff.mpr fun p ↦ ?_, by simp⟩, ?_⟩
      · have hpne : p.1 ≠ Fin.last d := fun heq ↦ hj₀ (heq ▸ p.2)
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hpne
        rw [show p = ⟨i.castSucc, hcast_mem i⟩ from Subtype.ext hi.symm]
        simp [α]
      · intro β ⟨hβ_mem, hβ_eq⟩
        have hinit : Fin.init β = α := funext fun i ↦ by
          change β i.castSucc = α i
          simpa [α] using (mem_planeFinset_iff.mp hβ_mem) ⟨i.castSucc, hcast_mem i⟩
        rw [← Fin.snoc_init_self β, hinit, ← hβ_eq, hinit]
    · intro hj₀ hF_eq
      have hlast_mem : Fin.last d ∈ F := by
        rw [hF_eq]; exact Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last k).symm, Finset.mem_univ _⟩
      have hother_mem : ∀ i : Fin d, i ≠ k → i.castSucc ∈ F := fun i hik ↦ by
        rw [hF_eq]
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hik (Fin.castSucc_inj.mp heq), Finset.mem_univ _⟩
      let y : Fin n := x₀ ⟨Fin.last d, hlast_mem⟩
      let α : Fin d → Fin n := fun i ↦
        if hi : i = k then ⟨0, hn⟩ else x₀ ⟨i.castSucc, hother_mem i hi⟩
      obtain ⟨z, hz_eq, hz_uniq⟩ :=
        (Function.bijective_iff_existsUnique (fun x ↦ Q (Function.update α k x))).mp (hQ k α) y
      refine ⟨(Fin.snoc (Function.update α k z) y : Fin (d + 1) → Fin n),
        ⟨mem_planeFinset_iff.mpr fun ⟨j, hp⟩ ↦ ?_, ?_⟩, ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j hp
        · intro _; simp [y]
        · intro hp; have hik : i ≠ k := fun heq ↦ hj₀ (heq ▸ hp); simp [α, hik]
      · simpa using hz_eq
      · intro β ⟨hβ_mem, hβ_eq⟩
        have hβ_last : β (Fin.last d) = y :=
          (mem_planeFinset_iff.mp hβ_mem) ⟨Fin.last d, hlast_mem⟩
        have hinit : Fin.init β = Function.update α k (β k.castSucc) := funext fun i ↦ by
          change β i.castSucc = Function.update α k (β k.castSucc) i
          by_cases hik : i = k
          · subst hik; simp
          · rw [Function.update_of_ne hik]
            simpa [α, hik] using (mem_planeFinset_iff.mp hβ_mem) ⟨i.castSucc, hother_mem i hik⟩
        have hzk : β k.castSucc = z := hz_uniq (β k.castSucc) (by dsimp only; rwa [← hinit, hβ_eq])
        rw [← Fin.snoc_init_self β, hinit, hzk, hβ_last]
  · intro hline k α
    rw [Function.bijective_iff_existsUnique]; intro y
    let F : Finset (Fin (d + 1)) := Finset.univ.erase k.castSucc
    have hF : F.card = (d + 1) - 1 := by simp [F]
    let x₀ : F → Fin n := fun p ↦ Fin.lastCases y (fun i ↦ α i) p.1
    obtain ⟨β, ⟨hβ_mem, hβ_eq⟩, hβ_uniq⟩ := hline F hF x₀
    have hβ_last : β (Fin.last d) = y := by
      have hlast_mem : Fin.last d ∈ F :=
        Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last k).symm, Finset.mem_univ _⟩
      simpa [x₀] using (mem_planeFinset_iff.mp hβ_mem) ⟨Fin.last d, hlast_mem⟩
    have hinit : Fin.init β = Function.update α k (β k.castSucc) := funext fun i ↦ by
      change β i.castSucc = Function.update α k (β k.castSucc) i
      by_cases hik : i = k
      · subst hik; simp
      · have hi_mem : i.castSucc ∈ F :=
          Finset.mem_erase.mpr ⟨fun heq ↦ hik (Fin.castSucc_inj.mp heq), Finset.mem_univ _⟩
        rw [Function.update_of_ne hik]
        simpa [x₀, hik] using (mem_planeFinset_iff.mp hβ_mem) ⟨i.castSucc, hi_mem⟩
    refine ⟨β k.castSucc, ?_, fun z hz ↦ ?_⟩
    · dsimp only; rw [← hinit, hβ_eq, hβ_last]
    · let β' : Fin (d + 1) → Fin n := Fin.snoc (Function.update α k z) y
      have hβ'_mem : β' ∈ planeFinset F x₀ := mem_planeFinset_iff.mpr fun ⟨j, hp⟩ ↦ by
        refine Fin.lastCases (fun _ ↦ by simp only [β', x₀, Fin.snoc_last, Fin.lastCases_last])
          (fun i hp ↦ ?_) j hp
        have hik : i ≠ k := fun heq ↦ (Finset.mem_erase.mp hp).1 (congrArg Fin.castSucc heq)
        simp only [β', x₀, Fin.snoc_castSucc, Fin.lastCases_castSucc, Function.update_of_ne hik]
      have hβ'_eq : Q (Fin.init β') = β' (Fin.last d) := by
        simp only [β', Fin.init_snoc, Fin.snoc_last]; exact hz
      simpa [β'] using congrFun (hβ_uniq β' ⟨hβ'_mem, hβ'_eq⟩) k.castSucc

/-- Converse and uniqueness of the correspondence between `d`-dimensional Latin hypercubes and
`(d + 1)`-dimensional permutations: for `1 ≤ n`, every `(d + 1)`-dimensional permutation `M` over
`ℝ` arises from a unique `d`-dimensional Latin hypercube `Q` via `latinHypercubeToPerm`. -/
theorem existsUnique_latinHypercube_of_isMultidimPerm {d n : ℕ} (hn : 1 ≤ n)
    {M : Hypermatrix (d + 1) (Fin n) ℝ} (hM : IsMultidimPerm M) :
    ∃! Q : Hypermatrix d (Fin n) (Fin n),
      IsLatinHypercube Q ∧ latinHypercubeToPerm (R := ℝ) Q = M := by
  classical
  obtain ⟨h01, hline⟩ := (isMultidimPerm_iff_unique_one_in_line (Nat.succ_pos d) M).mp hM
  let F : Finset (Fin (d + 1)) := Finset.univ.erase (Fin.last d)
  have hF : F.card = (d + 1) - 1 := by simp [F]
  let x₀ : (Fin d → Fin n) → F → Fin n := fun α p ↦ Fin.lastCases ⟨0, hn⟩ α p.1
  have hplane : ∀ (α : Fin d → Fin n) (β : Fin (d + 1) → Fin n),
      β ∈ planeFinset F (x₀ α) ↔ Fin.init β = α := by
    intro α β
    constructor
    · intro hβ
      funext i
      have hi : i.castSucc ∈ F :=
        Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩
      simpa [x₀, Fin.init] using (mem_planeFinset_iff.mp hβ) ⟨i.castSucc, hi⟩
    · intro hinit
      refine mem_planeFinset_iff.mpr fun ⟨j, hj⟩ ↦ ?_
      refine Fin.lastCases (fun hj ↦ absurd rfl (Finset.mem_erase.mp hj).1) (fun i _ ↦ ?_) j hj
      simpa [x₀, Fin.init] using congrFun hinit i
  let Q : Hypermatrix d (Fin n) (Fin n) := fun α ↦ (hline F hF (x₀ α)).choose (Fin.last d)
  have hQM : latinHypercubeToPerm (R := ℝ) Q = M := by
    funext β
    let α : Fin d → Fin n := Fin.init β
    let β₀ : Fin (d + 1) → Fin n := (hline F hF (x₀ α)).choose
    have hβ₀ := (hline F hF (x₀ α)).choose_spec
    have hβ₀_init : Fin.init β₀ = α := (hplane α β₀).mp hβ₀.1.1
    rw [latinHypercubeToPerm_apply]
    split_ifs with h
    · have hβ_eq : β = β₀ := by
        rw [← Fin.snoc_init_self β, ← Fin.snoc_init_self β₀, hβ₀_init]
        exact congrArg (fun y : Fin n ↦ (Fin.snoc α y : Fin (d + 1) → Fin n)) h.symm
      rw [hβ_eq, hβ₀.1.2]
    · exact ((h01 β).resolve_right fun hM1 ↦ h <| by
        have hβ_eq : β = β₀ := hβ₀.2 β ⟨(hplane α β).mpr rfl, hM1⟩
        exact congrFun hβ_eq.symm (Fin.last d)).symm
  refine ⟨Q, ⟨(isLatinHypercube_iff_isMultidimPerm hn Q).mpr (hQM.symm ▸ hM), hQM⟩, ?_⟩
  intro Q' ⟨_, hQ'M⟩
  funext α
  have h1 := congrFun (hQ'M.trans hQM.symm) (Fin.snoc α (Q' α))
  simp only [latinHypercubeToPerm_apply, Fin.init_snoc, Fin.snoc_last, ↓reduceIte] at h1
  split_ifs at h1 with heq
  · exact heq.symm
  · exact absurd h1 one_ne_zero

end LatinHypercube

/-! ### Transversals in Latin hypercubes -/

section Transversals

/-- A diagonal `D` in `Q : Hypermatrix d (Fin n) (Fin n)` is a *transversal* if all entries
`Q α` for `α ∈ D` are pairwise distinct. -/
def IsTransversal {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n))
    (D : Finset (Fin d → Fin n)) : Prop :=
  IsDiagonal D ∧ Set.InjOn Q D

theorem isTransversal_def {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n))
    (D : Finset (Fin d → Fin n)) :
    IsTransversal Q D = (IsDiagonal D ∧ Set.InjOn Q D) := rfl

@[simp, grind =]
theorem isTransversal_iff {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n))
    (D : Finset (Fin d → Fin n)) :
    IsTransversal Q D ↔ IsDiagonal D ∧ Set.InjOn Q D := Iff.rfl

/-- Computable decidability of `IsTransversal`. -/
instance instDecidablePredIsTransversal {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    DecidablePred (IsTransversal Q) := fun D ↦
  decidable_of_iff (IsDiagonal D ∧ ∀ α ∈ D, ∀ β ∈ D, Q α = Q β → α = β) (isTransversal_iff Q D).symm

/-- The finset of all transversals of `Q : Hypermatrix d (Fin n) (Fin n)`. -/
def transversals {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    Finset (Finset (Fin d → Fin n)) :=
  Finset.univ.filter (IsTransversal Q)

theorem transversals_def {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    transversals Q = Finset.univ.filter (IsTransversal Q) := rfl

@[simp, grind =]
theorem mem_transversals_iff {d n : ℕ} {Q : Hypermatrix d (Fin n) (Fin n)}
    {D : Finset (Fin d → Fin n)} :
    D ∈ transversals Q ↔ IsTransversal Q D := by simp [transversals_def]

private lemma snoc_apply_injective {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    Function.Injective (fun α : Fin d → Fin n ↦ (Fin.snoc α (Q α) : Fin (d + 1) → Fin n)) :=
  fun _ _ h ↦ by simpa using congrArg Fin.init h

/-- Lifting a transversal `D` of `Q` via `α ↦ Fin.snoc α (Q α)` yields a diagonal of
`Fin (d + 1) → Fin n` supported in the graph of `Q`. -/
theorem liftDiag_isDiagonal {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n))
    {D : Finset (Fin d → Fin n)} (hD : IsTransversal Q D) :
    IsDiagonal (D.image fun α ↦ (Fin.snoc α (Q α) : Fin (d + 1) → Fin n)) ∧
      ∀ β ∈ D.image (fun α ↦ (Fin.snoc α (Q α) : Fin (d + 1) → Fin n)),
        Q (Fin.init β) = β (Fin.last d) := by
  rcases (isTransversal_iff Q D).mp hD with ⟨hdiag, hinj⟩
  rcases (isDiagonal_iff D).mp hdiag with ⟨hcard, hdiff⟩
  refine ⟨(isDiagonal_iff _).mpr ⟨?_, ?_⟩, fun β hβ ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ (snoc_apply_injective Q), hcard]
  · intro β₁ hβ₁ β₂ hβ₂ hne l
    rcases Finset.mem_image.mp hβ₁ with ⟨α₁, hα₁, rfl⟩
    rcases Finset.mem_image.mp hβ₂ with ⟨α₂, hα₂, rfl⟩
    have hαne : α₁ ≠ α₂ := fun heq ↦ hne (by subst heq; rfl)
    refine Fin.lastCases ?_ (fun k ↦ ?_) l
    · simp only [Fin.snoc_last]; exact fun hq ↦ hαne (hinj hα₁ hα₂ hq)
    · simp only [Fin.snoc_castSucc]; exact hdiff α₁ hα₁ α₂ hα₂ hαne k
  · rcases Finset.mem_image.mp hβ with ⟨α, -, rfl⟩; simp

private lemma init_injOn_of_graph {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n))
    {D' : Finset (Fin (d + 1) → Fin n)}
    (hgraph : ∀ β ∈ D', Q (Fin.init β) = β (Fin.last d)) :
    Set.InjOn (Fin.init : (Fin (d + 1) → Fin n) → (Fin d → Fin n)) D' := by
  intro β₁ hβ₁ β₂ hβ₂ hinit
  have hlast : β₁ (Fin.last d) = β₂ (Fin.last d) := by
    rw [← hgraph β₁ hβ₁, ← hgraph β₂ hβ₂, hinit]
  rw [← Fin.snoc_init_self β₁, ← Fin.snoc_init_self β₂, hinit, hlast]

/-- Projecting a `(d + 1)`-dimensional diagonal supported in the graph of `Q` along `Fin.init`
yields a transversal of `Q`. -/
theorem image_init_isTransversal {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n))
    {D' : Finset (Fin (d + 1) → Fin n)} (hdiag : IsDiagonal D')
    (hgraph : ∀ β ∈ D', Q (Fin.init β) = β (Fin.last d)) :
    IsTransversal Q (D'.image Fin.init) := by
  rcases (isDiagonal_iff D').mp hdiag with ⟨hcard, hdiff⟩
  refine (isTransversal_iff Q _).mpr ⟨(isDiagonal_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn (init_injOn_of_graph Q hgraph), hcard]
  · intro α₁ hα₁ α₂ hα₂ hne k
    rcases Finset.mem_image.mp hα₁ with ⟨β₁, hβ₁, rfl⟩
    rcases Finset.mem_image.mp hα₂ with ⟨β₂, hβ₂, rfl⟩
    exact hdiff β₁ hβ₁ β₂ hβ₂ (fun heq ↦ hne (by subst heq; rfl)) k.castSucc
  · intro α₁ hα₁ α₂ hα₂ hq
    rcases Finset.mem_image.mp hα₁ with ⟨β₁, hβ₁, rfl⟩
    rcases Finset.mem_image.mp hα₂ with ⟨β₂, hβ₂, rfl⟩
    by_contra hne
    have hlast : β₁ (Fin.last d) = β₂ (Fin.last d) := by
      rw [← hgraph β₁ hβ₁, ← hgraph β₂ hβ₂, hq]
    exact hdiff β₁ hβ₁ β₂ hβ₂ (fun heq ↦ hne (by subst heq; rfl)) (Fin.last d) hlast

/-- Lifting the `Fin.init` projection of a graph-supported diagonal recovers the diagonal. -/
theorem liftDiag_image_init {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n))
    {D' : Finset (Fin (d + 1) → Fin n)}
    (hgraph : ∀ β ∈ D', Q (Fin.init β) = β (Fin.last d)) :
    (D'.image Fin.init).image (fun α ↦ (Fin.snoc α (Q α) : Fin (d + 1) → Fin n)) = D' := by
  ext β; simp only [Finset.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ by rw [hgraph γ hγ, Fin.snoc_init_self] at h; exact h ▸ hγ,
    fun hβ ↦ ⟨β, hβ, by rw [hgraph β hβ, Fin.snoc_init_self]⟩⟩

/-- Canonical bijection between transversals of `Q : Hypermatrix d (Fin n) (Fin n)` and
`(d + 1)`-dimensional diagonals supported in the graph of `Q`. -/
def transversalsEquivPermDiagonals {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    {D : Finset (Fin d → Fin n) // IsTransversal Q D} ≃
      {D' : Finset (Fin (d + 1) → Fin n) //
        IsDiagonal D' ∧ ∀ β ∈ D', Q (Fin.init β) = β (Fin.last d)} where
  toFun D := ⟨D.1.image fun α ↦ (Fin.snoc α (Q α) : Fin (d + 1) → Fin n),
    liftDiag_isDiagonal Q D.2⟩
  invFun D' := ⟨D'.1.image Fin.init, image_init_isTransversal Q D'.2.1 D'.2.2⟩
  left_inv D := Subtype.ext (by ext α; simp)
  right_inv D' := Subtype.ext (liftDiag_image_init Q D'.2.2)

/-- The number of transversals in `Q` equals the permanent of `latinHypercubeToPerm (R := ℕ) Q`. -/
theorem card_transversals_eq_permanent_nat {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    (transversals Q).card = (latinHypercubeToPerm (R := ℕ) Q).permanent := by
  have hgraph_of : ∀ (D' : Finset (Fin (d + 1) → Fin n)),
      (∏ β ∈ D', (latinHypercubeToPerm (R := ℕ) Q) β) ≠ 0 →
      ∀ β ∈ D', Q (Fin.init β) = β (Fin.last d) := fun D' hprod β hβ ↦ by
    simpa [latinHypercubeToPerm_apply] using fun h0 ↦ hprod (Finset.prod_eq_zero hβ h0)
  rw [permanent_def, Finset.card_eq_sum_ones]; symm
  refine Finset.sum_bij_ne_zero (fun D' _ _ ↦ D'.image Fin.init) ?_ ?_ ?_ ?_
  · intro D' hD' hprod
    exact mem_transversals_iff.mpr
      (image_init_isTransversal Q (mem_diagonals_iff.mp hD') (hgraph_of D' hprod))
  · intro D₁ _ hprod₁ D₂ _ hprod₂ himg
    have e1 := congrArg (Finset.image fun α : Fin d → Fin n ↦
      (Fin.snoc α (Q α) : Fin (d + 1) → Fin n)) himg
    rwa [liftDiag_image_init Q (hgraph_of D₁ hprod₁),
      liftDiag_image_init Q (hgraph_of D₂ hprod₂)] at e1
  · intro D hD _
    have hlift := liftDiag_isDiagonal Q (mem_transversals_iff.mp hD)
    refine ⟨D.image fun α ↦ (Fin.snoc α (Q α) : Fin (d + 1) → Fin n),
      mem_diagonals_iff.mpr hlift.1, ?_, by ext α; simp⟩
    have hprod1 : ∏ β ∈ D.image (fun α ↦ (Fin.snoc α (Q α) : Fin (d + 1) → Fin n)),
        (latinHypercubeToPerm (R := ℕ) Q) β = 1 :=
      Finset.prod_eq_one fun β hβ ↦ by simp [latinHypercubeToPerm_apply, hlift.2 β hβ]
    simp only [latinHypercubeToPerm_apply] at hprod1; simp [hprod1]
  · intro D' _ hprod
    exact Finset.prod_eq_one fun β hβ ↦ (isZeroOne_latinHypercubeToPerm (R := ℕ) Q β).resolve_left
      fun h0 ↦ hprod (Finset.prod_eq_zero hβ h0)

/-- Over `ℝ`, the number of transversals in `Q` equals
`(latinHypercubeToPerm (R := ℝ) Q).permanent`. -/
theorem card_transversals_eq_permanent_real {d n : ℕ} (Q : Hypermatrix d (Fin n) (Fin n)) :
    ((transversals Q).card : ℝ) = (latinHypercubeToPerm (R := ℝ) Q).permanent := by
  rw [card_transversals_eq_permanent_nat, permanent_def, permanent_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [Nat.cast_prod]
  exact Finset.prod_congr rfl fun β _ ↦ by dsimp [latinHypercubeToPerm]; split_ifs <;> simp

/-- Non-degenerate witness of a transversal in a `2`-dimensional Latin hypercube of order `3`. -/
theorem exists_isTransversal_three :
    ∃ (Q : Hypermatrix 2 (Fin 3) (Fin 3)) (D : Finset (Fin 2 → Fin 3)),
      IsLatinHypercube Q ∧ IsTransversal Q D := by
  let Q : Hypermatrix 2 (Fin 3) (Fin 3) := fun α ↦ α 0 + α 1
  let D : Finset (Fin 2 → Fin 3) := Finset.univ.image fun i : Fin 3 ↦ ![i, i]
  refine ⟨Q, D, ?_, ?_⟩
  · rw [isLatinHypercube_two_iff_isLatinSquare, isLatinSquare_iff]
    exact ⟨fun i ↦ (Equiv.addLeft i).bijective, fun j ↦ (Equiv.addRight j).bijective⟩
  · decide

end Transversals

/-! ### `t-(n, k, λ)` orthogonal arrays and `k`-stochastic correspondence -/

section OrthogonalArrays

/-- A `λ n^t × k` array `M` over `Fin n` is a *`t-(n, k, λ)` orthogonal array* if in every subset
`T` of `t` columns, every `t`-tuple `v : T → Fin n` appears in exactly `λ` rows.
Reuses `OrthogonalArray.IsOrthogonalArray`. -/
abbrev IsOrthogonalArray (t n k lam : ℕ) (M : Fin (lam * n ^ t) → Fin k → Fin n) : Prop :=
  OrthogonalArray.IsOrthogonalArray M t lam

theorem isOrthogonalArray_def (t n k lam : ℕ) (M : Fin (lam * n ^ t) → Fin k → Fin n) :
    IsOrthogonalArray t n k lam M = OrthogonalArray.IsOrthogonalArray M t lam := rfl

theorem isOrthogonalArray_iff (t n k lam : ℕ) (M : Fin (lam * n ^ t) → Fin k → Fin n) :
    IsOrthogonalArray t n k lam M ↔
      ∀ (T : Finset (Fin k)), T.card = t → ∀ v : T → Fin n,
        (Finset.univ.filter fun r : Fin (lam * n ^ t) ↦ ∀ p : T, M r p.1 = v p).card = lam := by
  rw [isOrthogonalArray_def, OrthogonalArray.isOrthogonalArray_iff]
  refine forall₃_congr fun T _ v ↦ ?_
  have hfilt : (Finset.univ.filter fun r : Fin (lam * n ^ t) ↦ (fun i : T ↦ M r i.1) = v) =
      Finset.univ.filter fun r : Fin (lam * n ^ t) ↦ ∀ p : T, M r p.1 = v p := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  rw [hfilt]

/-- The row-count hypermatrix of an array `M : Fin N → Fin k → Fin n`, recording how many rows of
`M` equal each multi-index `α : Fin k → Fin n`. -/
def oaCountMatrix {N k n : ℕ} (M : Fin N → Fin k → Fin n) : Hypermatrix k (Fin n) ℝ :=
  fun α ↦ ((Finset.univ.filter fun r : Fin N ↦ M r = α).card : ℝ)

theorem oaCountMatrix_def {N k n : ℕ} (M : Fin N → Fin k → Fin n) :
    oaCountMatrix M = fun α ↦ ((Finset.univ.filter fun r : Fin N ↦ M r = α).card : ℝ) := rfl

@[simp, grind =]
theorem oaCountMatrix_apply {N k n : ℕ} (M : Fin N → Fin k → Fin n) (α : Fin k → Fin n) :
    oaCountMatrix M α = ((Finset.univ.filter fun r : Fin N ↦ M r = α).card : ℝ) := rfl

private lemma sum_planeFinset_oaCountMatrix {N k n : ℕ}
    (M : Fin N → Fin k → Fin n) (F : Finset (Fin k)) (x₀ : F → Fin n) :
    (∑ α ∈ planeFinset F x₀, (Finset.univ.filter fun r : Fin N ↦ M r = α).card) =
      (Finset.univ.filter fun r : Fin N ↦ ∀ p : F, M r p.1 = x₀ p).card := by
  have hpart : (Finset.univ.filter fun r : Fin N ↦ M r ∈ planeFinset F x₀) =
      (planeFinset F x₀).biUnion fun α ↦
        Finset.univ.filter fun r : Fin N ↦ M r = α := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hr ↦ ⟨M r, hr, rfl⟩, fun ⟨α, hα, hMr⟩ ↦ hMr ▸ hα⟩
  have hdisj : Set.PairwiseDisjoint (planeFinset F x₀ : Set (Fin k → Fin n))
      fun α ↦ Finset.univ.filter fun r : Fin N ↦ M r = α := by
    intro α₁ _ α₂ _ hne
    change Disjoint (Finset.univ.filter fun r : Fin N ↦ M r = α₁)
      (Finset.univ.filter fun r : Fin N ↦ M r = α₂)
    rw [Finset.disjoint_left]; intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    exact hne (hr₁.symm.trans hr₂)
  rw [← Finset.card_biUnion hdisj, ← hpart]
  congr 1; ext r; simp [mem_planeFinset_iff]

/-- Rescaling the row-count hypermatrix of a `t-(n, k, λ)` orthogonal array (`t ≤ k`, `1 ≤ λ`) by
`λ⁻¹` produces a `(k - t)`-stochastic hypermatrix (fixing `t` coordinates leaves a `(k - t)`-plane
of sum `1`). -/
theorem IsOrthogonalArray.isKStochastic {t n k lam : ℕ}
    {M : Fin (lam * n ^ t) → Fin k → Fin n}
    (hM : IsOrthogonalArray t n k lam M) (htk : t ≤ k) (hlam : 1 ≤ lam) :
    ((lam : ℝ)⁻¹ • oaCountMatrix M).IsKStochastic (k - t) := by
  refine (isKStochastic_iff (k - t) _).mpr ⟨Nat.sub_le k t, ?_, ?_⟩
  · refine (isNonneg_iff _).mpr fun α ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, oaCountMatrix_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg lam)) (Nat.cast_nonneg _)
  · intro F hF x₀
    have hFt : F.card = t := by omega
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, oaCountMatrix_apply, ← Nat.cast_sum,
      sum_planeFinset_oaCountMatrix, (isOrthogonalArray_iff t n k lam M).mp hM F hFt x₀]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Conversely, if `t ≤ k`, `1 ≤ λ`, and the rescaled row-count hypermatrix
`(lam : ℝ)⁻¹ • oaCountMatrix M` of `M : Fin (lam * n ^ t) → Fin k → Fin n` is `(k - t)`-stochastic,
then `M` is a `t-(n, k, λ)` orthogonal array. -/
theorem isOrthogonalArray_of_isKStochastic {t n k lam : ℕ}
    {M : Fin (lam * n ^ t) → Fin k → Fin n}
    (hStoc : ((lam : ℝ)⁻¹ • oaCountMatrix M).IsKStochastic (k - t))
    (htk : t ≤ k) (hlam : 1 ≤ lam) :
    IsOrthogonalArray t n k lam M := by
  rcases (isKStochastic_iff (k - t) _).mp hStoc with ⟨-, -, hsum⟩
  rw [isOrthogonalArray_iff]
  intro T hT v
  have hcard : T.card = k - (k - t) := by omega
  have hplane := hsum T hcard v
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, oaCountMatrix_apply,
    ← Nat.cast_sum, sum_planeFinset_oaCountMatrix] at hplane
  have hlam0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((Finset.univ.filter fun r : Fin (lam * n ^ t) ↦
      ∀ p : T, M r p.1 = v p).card : ℕ) : ℝ) = (lam : ℝ) := by
    simpa using (inv_mul_eq_iff_eq_mul₀ hlam0).mp hplane
  exact Nat.cast_injective hcast

/-- Two-way correspondence between `t-(n, k, λ)` orthogonal arrays (`t ≤ k`, `1 ≤ λ`) and
`(k - t)`-stochasticity of their rescaled row-count hypermatrices. -/
theorem isOrthogonalArray_iff_isKStochastic {t n k lam : ℕ}
    (htk : t ≤ k) (hlam : 1 ≤ lam)
    (M : Fin (lam * n ^ t) → Fin k → Fin n) :
    IsOrthogonalArray t n k lam M ↔
      ((lam : ℝ)⁻¹ • oaCountMatrix M).IsKStochastic (k - t) :=
  ⟨fun hM ↦ hM.isKStochastic htk hlam,
   fun hStoc ↦ isOrthogonalArray_of_isKStochastic hStoc htk hlam⟩

/-- Converse realization of `(k - t)`-stochastic hypermatrices as orthogonal arrays: every
`k`-dimensional `(k - t)`-stochastic hypermatrix `A` of order `n` (`t ≤ k`, `1 ≤ λ`) for which
`λ • A` has natural-number entries arises as `(lam : ℝ)⁻¹ • oaCountMatrix M` for some `t-(n, k, λ)`
orthogonal array `M`. -/
theorem IsKStochastic.exists_orthogonalArray {t n k lam : ℕ}
    {A : Hypermatrix k (Fin n) ℝ}
    (hA : A.IsKStochastic (k - t)) (htk : t ≤ k) (hlam : 1 ≤ lam)
    (hInt : ∀ α : Fin k → Fin n, ∃ m : ℕ, (lam : ℝ) * A α = m) :
    ∃ M : Fin (lam * n ^ t) → Fin k → Fin n,
      IsOrthogonalArray t n k lam M ∧ (lam : ℝ)⁻¹ • oaCountMatrix M = A := by
  classical
  let C : Hypermatrix k (Fin n) ℕ := fun α ↦ Classical.choose (hInt α)
  have hC : ∀ α : Fin k → Fin n, (C α : ℝ) = (lam : ℝ) * A α :=
    fun α ↦ (Classical.choose_spec (hInt α)).symm
  have htot_real : ∑ α : Fin k → Fin n, A α = (n : ℝ) ^ t := by
    let x₀ : (∅ : Finset (Fin k)) → Fin n := fun p ↦ nomatch p.2
    have hpf : planeFinset (∅ : Finset (Fin k)) x₀ = Finset.univ := by
      ext α; simp [mem_planeFinset_iff]
    have hs := hA.sum_planeFinset (Nat.sub_le k t) le_rfl (by simp) x₀
    rwa [hpf, show k - (k - t) = t by omega] at hs
  have htot_nat : ∑ α : Fin k → Fin n, C α = lam * n ^ t := by
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_sum, hC, ← Finset.mul_sum, htot_real, Nat.cast_mul, Nat.cast_pow]
  have hcard_sigma :
      Fintype.card (Σ α : Fin k → Fin n, Fin (C α)) = Fintype.card (Fin (lam * n ^ t)) := by
    simp [Fintype.card_sigma, htot_nat]
  let e : Fin (lam * n ^ t) ≃ Σ α : Fin k → Fin n, Fin (C α) :=
    (Fintype.equivOfCardEq hcard_sigma).symm
  let M : Fin (lam * n ^ t) → Fin k → Fin n := fun r ↦ (e r).1
  have hcount : ∀ α : Fin k → Fin n,
      (Finset.univ.filter fun r : Fin (lam * n ^ t) ↦ M r = α).card = C α := by
    intro α
    have hbij : (Finset.univ : Finset (Fin (C α))).card =
        (Finset.univ.filter fun r : Fin (lam * n ^ t) ↦ M r = α).card :=
      Finset.card_bij (fun (i : Fin (C α)) _ ↦ e.symm ⟨α, i⟩)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [M]⟩)
        (fun i₁ _ i₂ _ h ↦ by simpa using (Sigma.mk.inj_iff.mp (e.symm.injective h)).2)
        (fun r hr ↦ by
          have hMr : (e r).1 = α := (Finset.mem_filter.mp hr).2
          rcases her : e r with ⟨β, i⟩
          have hβα : β = α := by simpa [her] using hMr
          subst hβα
          exact ⟨i, Finset.mem_univ _, by rw [← her, e.symm_apply_apply]⟩)
    simpa using hbij.symm
  have hMA : (lam : ℝ)⁻¹ • oaCountMatrix M = A := by
    have hlam0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, oaCountMatrix_apply, hcount α, hC α]
    exact inv_mul_cancel_left₀ hlam0 (A α)
  exact ⟨M, isOrthogonalArray_of_isKStochastic (hMA.symm ▸ hA) htk hlam, hMA⟩

/-- When `k = 2 * t` and `1 ≤ λ`, the rescaled row-count hypermatrix of a `t-(n, k, λ)` orthogonal
array is `t`-stochastic. -/
theorem IsOrthogonalArray.isKStochastic_self {t n k lam : ℕ}
    {M : Fin (lam * n ^ t) → Fin k → Fin n}
    (hM : IsOrthogonalArray t n k lam M) (hk : k = 2 * t) (hlam : 1 ≤ lam) :
    ((lam : ℝ)⁻¹ • oaCountMatrix M).IsKStochastic t := by
  have hkt : k - t = t := by omega
  simpa only [hkt] using hM.isKStochastic (by omega) hlam

/-- **Counterexample to the `t`-stochastic phrasing in Section 1 (line 65) when `k ≠ 2 * t`**:
the `2-(2, 3, 1)` orthogonal array built from `LatinSquare.add (Fin 2)` has a `(3 - 2) = 1`-
stochastic rescaled row-count hypermatrix that is not `2`-stochastic (every `2`-plane sum equals
`2` rather than `1`). -/
theorem oa_t_stochastic_counterexample :
    ∃ M : Fin (1 * 2 ^ 2) → Fin 3 → Fin 2,
      IsOrthogonalArray 2 2 3 1 M ∧
      (((1 : ℝ)⁻¹ • oaCountMatrix M).IsKStochastic (3 - 2)) ∧
      ¬ (((1 : ℝ)⁻¹ • oaCountMatrix M).IsKStochastic 2) := by
  let e : Fin (1 * 2 ^ 2) ≃ Fin 2 × Fin 2 :=
    (finCongr (by decide : 1 * 2 ^ 2 = 2 * 2)).trans finProdFinEquiv.symm
  let M : Fin (1 * 2 ^ 2) → Fin 3 → Fin 2 :=
    fun r ↦ ![(e r).1, (e r).2, LatinSquare.add (Fin 2) (e r).1 (e r).2]
  have hOA : IsOrthogonalArray 2 2 3 1 M := by
    rw [isOrthogonalArray_iff]
    decide
  have h1 : (((1 : ℝ)⁻¹ • oaCountMatrix M).IsKStochastic (3 - 2)) := by
    simpa using hOA.isKStochastic (by decide) (by decide)
  refine ⟨M, hOA, h1, fun h2 ↦ ?_⟩
  have hsum1 := h1.sum_planeFinset (F := {(0 : Fin 3)}) (r := 2)
    (by decide) (by decide) (by decide) (fun _ ↦ 0)
  have hsum2 := ((isKStochastic_iff 2 _).mp h2).2.2 {(0 : Fin 3)} (by decide) (fun _ ↦ 0)
  rw [hsum2] at hsum1
  norm_num at hsum1

end OrthogonalArrays

/-! ### Multiary quasigroups, composition, and direct product -/

namespace MultiaryOp

/-- A `d`-ary operation `f : (Fin d → α) → α` is a *`d`-ary quasigroup* if fixing any `d - 1`
coordinates yields a bijection in the remaining coordinate (equivalently, a Latin hypercube). -/
abbrev IsQuasigroup {d : ℕ} {α : Type*} (f : (Fin d → α) → α) : Prop :=
  LatinSquare.IsLatinHypercube f

private theorem isQuasigroup_iff {d : ℕ} {α : Type*} {f : (Fin d → α) → α} :
    IsQuasigroup f ↔
      ∀ (k : Fin d) (x : Fin d → α), Function.Bijective (fun a ↦ f (Function.update x k a)) :=
  LatinSquare.isLatinHypercube_iff

private theorem isQuasigroup_iff_existsUnique {d : ℕ} {α : Type*} {f : (Fin d → α) → α} :
    IsQuasigroup f ↔
      ∀ (k : Fin d) (x : Fin d → α) (y : α), ∃! z : α, f (Function.update x k z) = y :=
  LatinSquare.isLatinHypercube_iff_existsUnique

end MultiaryOp

section MultiQuasigroups

/-- A `d`-ary operation `f : (Fin d → Fin n) → Fin n` is a *`d`-ary quasigroup* of order `n` if
`f x = y` has a unique solution in every coordinate when `y` and the remaining `d - 1` coordinates
are fixed. Reuses `MultiaryOp.IsQuasigroup`. -/
abbrev IsMultiQuasigroup {d n : ℕ} (f : (Fin d → Fin n) → Fin n) : Prop :=
  MultiaryOp.IsQuasigroup f

theorem isMultiQuasigroup_def {d n : ℕ} (f : (Fin d → Fin n) → Fin n) :
    IsMultiQuasigroup f = MultiaryOp.IsQuasigroup f := rfl

theorem isMultiQuasigroup_iff {d n : ℕ} (f : (Fin d → Fin n) → Fin n) :
    IsMultiQuasigroup f ↔
      ∀ (k : Fin d) (x : Fin d → Fin n) (y : Fin n),
        ∃! z : Fin n, f (Function.update x k z) = y :=
  MultiaryOp.isQuasigroup_iff_existsUnique

/-- A `d`-ary operation on `Fin n` is a `d`-ary quasigroup if and only if its Cayley table is a
`d`-dimensional Latin hypercube. -/
theorem isMultiQuasigroup_iff_isLatinHypercube {d n : ℕ} (f : (Fin d → Fin n) → Fin n) :
    IsMultiQuasigroup f ↔ IsLatinHypercube f := by
  rw [isMultiQuasigroup_def, MultiaryOp.isQuasigroup_iff, isLatinHypercube_def]

/-- The `(d + 1)`-dimensional graph hypermatrix `M^f` of `f : (Fin d → Fin n) → Fin n`, defined so
that `quasigroupPerm f (Fin.cons x₀ x) = if f x = x₀ then 1 else 0`. -/
def quasigroupPerm {d n : ℕ} {R : Type*} [Zero R] [One R]
    (f : (Fin d → Fin n) → Fin n) : Hypermatrix (d + 1) (Fin n) R :=
  fun α ↦ if f (Fin.tail α) = α 0 then 1 else 0
theorem quasigroupPerm_def {d n : ℕ} {R : Type*} [Zero R] [One R]
    (f : (Fin d → Fin n) → Fin n) :
    (quasigroupPerm (R := R) f) = fun α ↦ if f (Fin.tail α) = α 0 then 1 else 0 := rfl
@[simp, grind =]
theorem quasigroupPerm_apply {d n : ℕ} {R : Type*} [Zero R] [One R]
    (f : (Fin d → Fin n) → Fin n) (α : Fin (d + 1) → Fin n) :
    (quasigroupPerm (R := R) f) α = if f (Fin.tail α) = α 0 then 1 else 0 := rfl
@[grind =]
theorem quasigroupPerm_cons {d n : ℕ} {R : Type*} [Zero R] [One R]
    (f : (Fin d → Fin n) → Fin n) (x₀ : Fin n) (x : Fin d → Fin n) :
    (quasigroupPerm (R := R) f) (Fin.cons x₀ x) = if f x = x₀ then 1 else 0 := rfl

private def rotateLastEquiv (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last d) Fin.castSucc
  left_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)
  right_inv := Fin.cases (by simp) (fun _ ↦ by simp)

private lemma latinHypercubeToPerm_comp_rotateLastEquiv {d n : ℕ} {R : Type*} [Zero R] [One R]
    (f : (Fin d → Fin n) → Fin n) :
    (fun α ↦ (latinHypercubeToPerm (R := R) f) (α ∘ rotateLastEquiv d)) =
      quasigroupPerm (R := R) f := by
  funext α
  simp only [latinHypercubeToPerm_apply, quasigroupPerm_apply, Function.comp_apply,
    rotateLastEquiv, Equiv.coe_fn_mk, Fin.lastCases_last]
  have hinit : Fin.init (α ∘ fun i ↦ Fin.lastCases 0 Fin.succ i) = Fin.tail α := by
    funext k; simp [Fin.init, Fin.tail]
  rw [hinit]

/-- The graph hypermatrix `quasigroupPerm (R := ℝ) f` of a `d`-ary quasigroup `f` of order
`1 ≤ n` is a `(d + 1)`-dimensional permutation. -/
theorem IsMultiQuasigroup.isMultidimPerm {d n : ℕ} (hn : 1 ≤ n)
    {f : (Fin d → Fin n) → Fin n} (hf : IsMultiQuasigroup f) :
    IsMultidimPerm (quasigroupPerm (R := ℝ) f) := by
  rw [← latinHypercubeToPerm_comp_rotateLastEquiv]
  exact isMultidimPerm_comp_equiv _ (rotateLastEquiv d)
    ((isLatinHypercube_iff_isMultidimPerm hn f).mp
      ((isMultiQuasigroup_iff_isLatinHypercube f).mp hf))

/-- The number of transversals in a `d`-ary quasigroup `f`. -/
def quasigroupTransversalCount {d n : ℕ} (f : (Fin d → Fin n) → Fin n) : ℕ :=
  (transversals f).card

theorem quasigroupTransversalCount_def {d n : ℕ} (f : (Fin d → Fin n) → Fin n) :
    quasigroupTransversalCount f = (transversals f).card := rfl

/-- The transversal count of `f` equals the permanent of `quasigroupPerm (R := ℕ) f`. -/
theorem quasigroupTransversalCount_eq_permanent_nat {d n : ℕ}
    (f : (Fin d → Fin n) → Fin n) :
    quasigroupTransversalCount f = (quasigroupPerm (R := ℕ) f).permanent := by
  rw [quasigroupTransversalCount_def, card_transversals_eq_permanent_nat,
    ← latinHypercubeToPerm_comp_rotateLastEquiv, permanent_eq_of_perm_coords]

/-- Over `ℝ`, the transversal count of `f` equals `(quasigroupPerm (R := ℝ) f).permanent`. -/
theorem quasigroupTransversalCount_eq_permanent_real {d n : ℕ}
    (f : (Fin d → Fin n) → Fin n) :
    (quasigroupTransversalCount f : ℝ) = (quasigroupPerm (R := ℝ) f).permanent := by
  rw [quasigroupTransversalCount_def, card_transversals_eq_permanent_real,
    ← latinHypercubeToPerm_comp_rotateLastEquiv, permanent_eq_of_perm_coords]

/-- Input tuple to `f` in `quasigroupComp hd₁ f g x`. -/
def compArg {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁)
    (g : (Fin d₂ → Fin n) → Fin n) (x : Fin (d₁ - 1 + d₂) → Fin n) : Fin d₁ → Fin n :=
  fun k ↦ (Fin.snoc (fun i : Fin (d₁ - 1) ↦ x (Fin.castAdd d₂ i))
    (g (fun j : Fin d₂ ↦ x (Fin.natAdd (d₁ - 1) j))) : Fin (d₁ - 1 + 1) → Fin n)
    (k.cast (Nat.sub_add_cancel hd₁).symm)

/-- Composition `f · g` of a `d₁`-ary operation `f` (`1 ≤ d₁`) and a `d₂`-ary operation `g`,
substituting `g` into the last argument of `f`. -/
def quasigroupComp {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁)
    (f : (Fin d₁ → Fin n) → Fin n) (g : (Fin d₂ → Fin n) → Fin n) :
    (Fin (d₁ - 1 + d₂) → Fin n) → Fin n :=
  fun x ↦ f (compArg hd₁ g x)
theorem quasigroupComp_def {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁)
    (f : (Fin d₁ → Fin n) → Fin n) (g : (Fin d₂ → Fin n) → Fin n) :
    quasigroupComp hd₁ f g = fun x ↦ f (compArg hd₁ g x) := rfl
@[simp, grind =]
theorem quasigroupComp_apply {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁)
    (f : (Fin d₁ → Fin n) → Fin n) (g : (Fin d₂ → Fin n) → Fin n)
    (x : Fin (d₁ - 1 + d₂) → Fin n) :
    quasigroupComp hd₁ f g x = f (compArg hd₁ g x) := rfl

private lemma comp_arg_update_castAdd {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁)
    (g : (Fin d₂ → Fin n) → Fin n) (x : Fin (d₁ - 1 + d₂) → Fin n)
    (i : Fin (d₁ - 1)) (z : Fin n) :
    compArg hd₁ g (Function.update x (Fin.castAdd d₂ i) z) =
      Function.update (compArg hd₁ g x) ((Fin.castSucc i).cast (Nat.sub_add_cancel hd₁)) z := by
  have htail : (fun j : Fin d₂ ↦ Function.update x (Fin.castAdd d₂ i) z (Fin.natAdd (d₁ - 1) j)) =
      fun j : Fin d₂ ↦ x (Fin.natAdd (d₁ - 1) j) := funext fun j ↦ by
    have hne : Fin.natAdd (d₁ - 1) j ≠ Fin.castAdd d₂ i := fun h ↦ by
      have hval := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
    exact Function.update_of_ne hne z x
  funext k; simp only [compArg, htail]
  by_cases hk : k = (Fin.castSucc i).cast (Nat.sub_add_cancel hd₁)
  · subst hk; simp
  · rw [Function.update_of_ne hk]; simp only [compArg]
    generalize hm : k.cast (Nat.sub_add_cancel hd₁).symm = m
    have hm_ne : m ≠ Fin.castSucc i := fun h ↦
      hk (by have := congrArg (Fin.cast (Nat.sub_add_cancel hd₁)) (hm.trans h); simpa using this)
    refine Fin.lastCases (fun _ ↦ by simp) (fun a ha ↦ ?_) m hm_ne
    have hai : a ≠ i := fun h ↦ ha (congrArg Fin.castSucc h)
    have hne : Fin.castAdd d₂ a ≠ Fin.castAdd d₂ i := fun h ↦ hai (Fin.castAdd_inj.mp h)
    simp [Function.update_of_ne hne]

private lemma comp_arg_update_natAdd {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁)
    (g : (Fin d₂ → Fin n) → Fin n) (x : Fin (d₁ - 1 + d₂) → Fin n)
    (j : Fin d₂) (z : Fin n) :
    compArg hd₁ g (Function.update x (Fin.natAdd (d₁ - 1) j) z) =
      Function.update (compArg hd₁ g x) ((Fin.last (d₁ - 1)).cast (Nat.sub_add_cancel hd₁))
        (g (Function.update (fun b : Fin d₂ ↦ x (Fin.natAdd (d₁ - 1) b)) j z)) := by
  have hhead :
      (fun a : Fin (d₁ - 1) ↦ Function.update x (Fin.natAdd (d₁ - 1) j) z (Fin.castAdd d₂ a)) =
      fun a : Fin (d₁ - 1) ↦ x (Fin.castAdd d₂ a) := funext fun a ↦ by
    have hne : Fin.castAdd d₂ a ≠ Fin.natAdd (d₁ - 1) j := fun h ↦ by
      have hval := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
    exact Function.update_of_ne hne z x
  have htail :
      (fun b : Fin d₂ ↦ Function.update x (Fin.natAdd (d₁ - 1) j) z (Fin.natAdd (d₁ - 1) b)) =
      Function.update (fun b : Fin d₂ ↦ x (Fin.natAdd (d₁ - 1) b)) j z := funext fun b ↦ by
    by_cases hbj : b = j
    · subst hbj; simp
    · have hne : Fin.natAdd (d₁ - 1) b ≠ Fin.natAdd (d₁ - 1) j := fun h ↦ hbj (Fin.ext (by
        have hval := congrArg Fin.val h; simp only [Fin.val_natAdd] at hval; omega))
      rw [Function.update_of_ne hne, Function.update_of_ne hbj]
  funext k; simp only [compArg, hhead, htail]
  by_cases hk : k = (Fin.last (d₁ - 1)).cast (Nat.sub_add_cancel hd₁)
  · subst hk; simp
  · rw [Function.update_of_ne hk]; simp only [compArg]
    generalize hm : k.cast (Nat.sub_add_cancel hd₁).symm = m
    have hm_ne : m ≠ Fin.last (d₁ - 1) := fun h ↦
      hk (by have := congrArg (Fin.cast (Nat.sub_add_cancel hd₁)) (hm.trans h); simpa using this)
    exact Fin.lastCases (fun h ↦ absurd rfl h) (fun _ _ ↦ by simp) m hm_ne

/-- The composition `quasigroupComp hd₁ f g` of a `d₁`-ary quasigroup (`1 ≤ d₁`) and a `d₂`-ary
quasigroup of order `n` is a `(d₁ - 1 + d₂)`-ary quasigroup of order `n`. -/
theorem IsMultiQuasigroup.comp {d₁ d₂ n : ℕ} {hd₁ : 1 ≤ d₁}
    {f : (Fin d₁ → Fin n) → Fin n} {g : (Fin d₂ → Fin n) → Fin n}
    (hf : IsMultiQuasigroup f) (hg : IsMultiQuasigroup g) :
    IsMultiQuasigroup (quasigroupComp hd₁ f g) := by
  rw [isMultiQuasigroup_iff] at hf hg ⊢
  intro k x y
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [quasigroupComp_apply, comp_arg_update_castAdd]
    exact hf ((Fin.castSucc i).cast (Nat.sub_add_cancel hd₁)) _ y
  · simp only [quasigroupComp_apply, comp_arg_update_natAdd]
    let lastIdx : Fin d₁ := (Fin.last (d₁ - 1)).cast (Nat.sub_add_cancel hd₁)
    obtain ⟨w, hw_eq, hw_uniq⟩ := hf lastIdx (compArg hd₁ g x) y
    obtain ⟨z, hz_eq, hz_uniq⟩ := hg j (fun b : Fin d₂ ↦ x (Fin.natAdd (d₁ - 1) b)) w
    exact ⟨z, by dsimp only; rw [hz_eq]; exact hw_eq, fun z' hz' ↦ hz_uniq z' (hw_uniq _ hz')⟩

/-- Direct product `f × g` of two `d`-ary operations `f` of order `n₁` and `g` of order `n₂`,
identified on `Fin (n₁ * n₂)` via `finProdFinEquiv`. -/
def quasigroupDirectProd {d n₁ n₂ : ℕ}
    (f : (Fin d → Fin n₁) → Fin n₁) (g : (Fin d → Fin n₂) → Fin n₂) :
    (Fin d → Fin (n₁ * n₂)) → Fin (n₁ * n₂) :=
  fun x ↦ finProdFinEquiv
    (f (fun i ↦ (finProdFinEquiv.symm (x i)).1), g (fun i ↦ (finProdFinEquiv.symm (x i)).2))
theorem quasigroupDirectProd_def {d n₁ n₂ : ℕ}
    (f : (Fin d → Fin n₁) → Fin n₁) (g : (Fin d → Fin n₂) → Fin n₂) :
    quasigroupDirectProd f g = fun x ↦ finProdFinEquiv
      (f (fun i ↦ (finProdFinEquiv.symm (x i)).1),
       g (fun i ↦ (finProdFinEquiv.symm (x i)).2)) := rfl
@[simp, grind =]
theorem quasigroupDirectProd_apply {d n₁ n₂ : ℕ}
    (f : (Fin d → Fin n₁) → Fin n₁) (g : (Fin d → Fin n₂) → Fin n₂)
    (x : Fin d → Fin (n₁ * n₂)) :
    quasigroupDirectProd f g x = finProdFinEquiv
      (f (fun i ↦ (finProdFinEquiv.symm (x i)).1),
       g (fun i ↦ (finProdFinEquiv.symm (x i)).2)) := rfl

/-- Coordinatewise characterization of `quasigroupDirectProd f g x = y`. -/
theorem quasigroupDirectProd_eq_iff {d n₁ n₂ : ℕ}
    (f : (Fin d → Fin n₁) → Fin n₁) (g : (Fin d → Fin n₂) → Fin n₂)
    (x : Fin d → Fin (n₁ * n₂)) (y : Fin (n₁ * n₂)) :
    quasigroupDirectProd f g x = y ↔
      f (fun i ↦ (finProdFinEquiv.symm (x i)).1) = (finProdFinEquiv.symm y).1 ∧
        g (fun i ↦ (finProdFinEquiv.symm (x i)).2) = (finProdFinEquiv.symm y).2 := by
  rw [quasigroupDirectProd_apply, ← finProdFinEquiv.eq_symm_apply, Prod.ext_iff]

/-- The direct product `quasigroupDirectProd f g` of two `d`-ary quasigroups of orders `n₁` and
`n₂` is a `d`-ary quasigroup of order `n₁ * n₂`. -/
theorem IsMultiQuasigroup.directProd {d n₁ n₂ : ℕ}
    {f : (Fin d → Fin n₁) → Fin n₁} {g : (Fin d → Fin n₂) → Fin n₂}
    (hf : IsMultiQuasigroup f) (hg : IsMultiQuasigroup g) :
    IsMultiQuasigroup (quasigroupDirectProd f g) := by
  rw [isMultiQuasigroup_iff] at hf hg ⊢
  intro k x y
  let x₁ : Fin d → Fin n₁ := fun i ↦ (finProdFinEquiv.symm (x i)).1
  let x₂ : Fin d → Fin n₂ := fun i ↦ (finProdFinEquiv.symm (x i)).2
  obtain ⟨z₁, hz₁_eq, hz₁_uniq⟩ := hf k x₁ (finProdFinEquiv.symm y).1
  obtain ⟨z₂, hz₂_eq, hz₂_uniq⟩ := hg k x₂ (finProdFinEquiv.symm y).2
  have hproj : ∀ z : Fin (n₁ * n₂),
      quasigroupDirectProd f g (Function.update x k z) = y ↔
        (finProdFinEquiv.symm z).1 = z₁ ∧ (finProdFinEquiv.symm z).2 = z₂ := by
    intro z; rw [quasigroupDirectProd_eq_iff]
    have hu₁ : (fun i ↦ (finProdFinEquiv.symm (Function.update x k z i)).1) =
        Function.update x₁ k (finProdFinEquiv.symm z).1 := funext fun i ↦ by
      by_cases hik : i = k <;> simp [x₁, hik]
    have hu₂ : (fun i ↦ (finProdFinEquiv.symm (Function.update x k z i)).2) =
        Function.update x₂ k (finProdFinEquiv.symm z).2 := funext fun i ↦ by
      by_cases hik : i = k <;> simp [x₂, hik]
    rw [hu₁, hu₂]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hz₁_uniq _ h1, hz₂_uniq _ h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hz₁_eq, h2 ▸ hz₂_eq⟩⟩
  refine ⟨finProdFinEquiv (z₁, z₂), (hproj _).mpr (by simp), fun z hz ↦ ?_⟩
  rcases (hproj z).mp hz with ⟨h1, h2⟩
  exact finProdFinEquiv.symm.injective (Prod.ext (by simpa using h1) (by simpa using h2))

/-- Non-degenerate witness of a `2`-ary quasigroup of order `2`. -/
theorem exists_isMultiQuasigroup_two :
    ∃ f : (Fin 2 → Fin 2) → Fin 2, IsMultiQuasigroup f := by
  refine ⟨fun x ↦ x 0 + x 1, (isMultiQuasigroup_iff_isLatinHypercube _).mpr ?_⟩
  rw [isLatinHypercube_two_iff_isLatinSquare, isLatinSquare_iff]
  exact ⟨fun i ↦ (Equiv.addLeft i).bijective, fun j ↦ (Equiv.addRight j).bijective⟩

end MultiQuasigroups

end Papers.arxiv_2303_17278
