module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "How Jellyfish
   Characterise Alternating Group Equivariant Neural Networks", arXiv:2301.10152 (v1),
   https://arxiv.org/abs/2301.10152. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10152.SymmetricBasis

/-!
# Orbit Splitting Under $A_n$ and Dimension of $\mathrm{Hom}_{A_n}$ Space

This module formalizes the $S_n$-orbit splitting dichotomy under $A_n$ and the resulting
dimension formula from Section 6 of Pearce-Crump, *How Jellyfish Characterise Alternating Group
Equivariant Neural Networks* (`arXiv:2301.10152v1`) for $V = \mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2301_10152.anOrbit`, `Papers.arxiv_2301_10152.anOddCosetOrbit`:
  even-permutation ($A_n$) orbits and odd-permutation coset orbits inside an $S_n$-orbit.
* `Papers.arxiv_2301_10152.anOrbit_eq_snOrbit_of_card_parts_le`:
  when $\pi \in \Pi_{m, n}$ has $t \le n - 2$ blocks, $O_{S_n}(u_\pi)$ does not split under $A_n$.
* `Papers.arxiv_2301_10152.SplittingSetPartition`,
  `Papers.arxiv_2301_10152.perm_eq_one_of_comp_canonicalTuple_eq`,
  `Papers.arxiv_2301_10152.snOrbit_eq_union_anOrbit`:
  when $n \ge 2$ and $\pi \in \Pi_{m, n}$ has $t \in \{n - 1, n\}$ blocks, $O_{S_n}(u_\pi)$
  partitions into the two disjoint $A_n$-orbits `anOrbit (canonicalTuple π.1)` and
  `anOddCosetOrbit π`.
* `Papers.arxiv_2301_10152.AnBasisIndex`, `Papers.arxiv_2301_10152.anHomDimension`,
  `Papers.arxiv_2301_10152.card_anBasisIndex`:
  the indexing set for the standard basis of
  $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$ and its
  dimension formula (Theorems 6.2 and 6.3).

## Source correspondence

Source file: `jellyfish.tex` (`arXiv:2301.10152v1`):
* Section 6: `anOrbit`, `anOddCosetOrbit`, `anOrbit_eq_snOrbit_of_card_parts_le`,
  `SplittingSetPartition`, `snOrbit_eq_union_anOrbit`, `disjoint_anOrbit_anOddCosetOrbit`,
  `AnBasisIndex`, `anHomDimension`, `card_anBasisIndex`, `card_anBasisIndex_pos`.

## Formalization Notes

* Theorems `SnOrbitSplit`, `AnSetPart`, and `Andimension` in Section 6 are stated for
  $n \in \mathbb{Z}_{\ge 1}$, whereas for $n = 1$ we have $S_1 = A_1 = \{1\}$, so an orbit of a
  $1$-block partition has size $1$ and does not split into two $A_1$-orbits; additionally,
  Theorem `Andimension` starts its first sum at $t = 1$, omitting the $t = 0$ term when
  $l = k = 0$. Here we require $2 \le n$ and state `anHomDimension` with $t \in [0, n-2]$
  (which agrees with $t \in [1, n-2]$ whenever $1 \le l + k$, `card_anBasisIndex_pos`).
-/

@[expose] public section

open scoped Finset TensorProduct

namespace Papers.arxiv_2301_10152

/-! ### $A_n$-orbits and the splitting dichotomy for $S_n$-orbits (Theorem 6.1) -/

/-- The $A_n$-orbit $O_{A_n}(u)$ of a tuple $u : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$. -/
def anOrbit {m n : ℕ} (u : Fin m → Fin n) : Set (Fin m → Fin n) :=
  Set.range fun g : alternatingGroup (Fin n) ↦ (g : Equiv.Perm (Fin n)) ∘ u

/-- Membership in $O_{A_n}(u)$ unfolds to existence of $g \in A_n$ with $g \circ u = v$. -/
@[simp]
theorem mem_anOrbit_iff {m n : ℕ} (u v : Fin m → Fin n) :
    v ∈ anOrbit u ↔ ∃ g : alternatingGroup (Fin n), (g : Equiv.Perm (Fin n)) ∘ u = v :=
  Iff.rfl

/-- Every $A_n$-orbit is contained in the corresponding $S_n$-orbit. -/
theorem anOrbit_subset_snOrbit {m n : ℕ} (u : Fin m → Fin n) :
    anOrbit u ⊆ snOrbit u := by
  rintro _ ⟨g, rfl⟩
  exact ⟨(g : Equiv.Perm (Fin n)), rfl⟩

/-- Left action of $A_n$ preserves `anOrbit u`. -/
theorem comp_mem_anOrbit {m n : ℕ} {u v : Fin m → Fin n} (hv : v ∈ anOrbit u)
    (g : alternatingGroup (Fin n)) :
    (g : Equiv.Perm (Fin n)) ∘ v ∈ anOrbit u := by
  obtain ⟨h, rfl⟩ := hv
  refine ⟨g * h, ?_⟩
  ext x
  simp

/-- The image of `canonicalTuple π` has cardinality equal to `#π.1.parts`. -/
theorem card_image_canonicalTuple {m n : ℕ} (π : RestrictedSetPartition m n) :
    #(Finset.univ.image (canonicalTuple π)) = #π.1.parts := by
  rw [← card_parts_fiberSetPartition]
  change #(fiberRestrictedSetPartition (canonicalTuple π)).1.parts = #π.1.parts
  rw [fiberRestrictedSetPartition_canonicalTuple]

/-- **Non-splitting case of Theorem 6.1**: if $\pi \in \Pi_{m, n}$ has $t \le n - 2$ blocks,
then $O_{S_n}(u_\pi)$ does not split: $O_{A_n}(u_\pi) = O_{S_n}(u_\pi)$. -/
theorem anOrbit_eq_snOrbit_of_card_parts_le {m n : ℕ} (π : RestrictedSetPartition m n)
    (ht : #π.1.parts ≤ n - 2) :
    anOrbit (canonicalTuple π) = snOrbit (canonicalTuple π) := by
  apply Set.Subset.antisymm (anOrbit_subset_snOrbit _)
  rintro _ ⟨σ, rfl⟩
  by_cases hσ : σ ∈ alternatingGroup (Fin n)
  · exact ⟨⟨σ, hσ⟩, rfl⟩
  · have hn2 : 2 ≤ n := by
      by_contra hn
      have hfin : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      have hperm : Subsingleton (Equiv.Perm (Fin n)) := inferInstance
      exact hσ (Subsingleton.elim σ 1 ▸ (alternatingGroup (Fin n)).one_mem)
    have hcompl : 2 ≤ #(Finset.univ \ Finset.univ.image (canonicalTuple π)) := by
      set k := #π.1.parts
      have hk1 : k ≤ n - 2 := ht
      have himg : #(Finset.univ.image (canonicalTuple π)) = k := by
        convert card_image_canonicalTuple π
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        himg]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcompl
    rw [Finset.mem_sdiff, Finset.mem_image] at ha hb
    have hnot_a : ∀ x : Fin m, canonicalTuple π x ≠ a := fun x hx ↦
      ha.2 ⟨x, Finset.mem_univ x, hx⟩
    have hnot_b : ∀ x : Fin m, canonicalTuple π x ≠ b := fun x hx ↦
      hb.2 ⟨x, Finset.mem_univ x, hx⟩
    let τ : Equiv.Perm (Fin n) := Equiv.swap a b
    have hτ_fix : τ ∘ canonicalTuple π = canonicalTuple π := by
      funext x
      simp [τ, Equiv.swap_apply_of_ne_of_ne (hnot_a x) (hnot_b x)]
    have hσ_sign : Equiv.Perm.sign σ = -1 := by
      have hne1 : Equiv.Perm.sign σ ≠ 1 := fun h1 ↦
        hσ (Equiv.Perm.mem_alternatingGroup.2 h1)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact absurd h1 hne1
      · exact hm1
    have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
    have hστ_mem : σ * τ ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, hσ_sign, hτ_sign]
      decide
    refine ⟨⟨σ * τ, hστ_mem⟩, ?_⟩
    change (σ * τ) ∘ canonicalTuple π = σ ∘ canonicalTuple π
    rw [Equiv.Perm.coe_mul, Function.comp_assoc, hτ_fix]

/-- Set partitions $\pi \in \Pi_{m, n}$ having either $n - 1$ or $n$ blocks (the splitting regime
for $n \ge 2$). -/
abbrev SplittingSetPartition (m n : ℕ) :=
  {π : RestrictedSetPartition m n // #π.1.parts = n - 1 ∨ #π.1.parts = n}

/-- For $n \ge 2$ and $\pi \in \Pi_{m, n}$ with $t \in \{n - 1, n\}$ blocks, the stabilizer of
$u_\pi$ in $S_n$ is trivial (hence its stabilizer in $A_n$ is also trivial). -/
theorem perm_eq_one_of_comp_canonicalTuple_eq {m n : ℕ} (π : SplittingSetPartition m n)
    {σ : Equiv.Perm (Fin n)} (h : σ ∘ canonicalTuple π.1 = canonicalTuple π.1) :
    σ = 1 := by
  refine Equiv.ext fun c ↦ ?_
  rw [Equiv.Perm.coe_one, id_eq]
  set S : Finset (Fin n) := Finset.univ.image (canonicalTuple π.1)
  have hS_fix : ∀ s ∈ S, σ s = s := by
    intro s hs
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    exact congr_fun h x
  by_cases hcS : c ∈ S
  · exact hS_fix c hcS
  · have hσc_not_S : σ c ∉ S := by
      intro hmem
      have hfix := hS_fix (σ c) hmem
      exact hcS ((σ.injective hfix) ▸ hmem)
    have hScard : #S = #π.1.1.parts := card_image_canonicalTuple π.1
    have hcompl_le : #(Finset.univ \ S) ≤ 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hScard]
      rcases π.2 with h1 | h2 <;> omega
    have hc_mem : c ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ c, hcS⟩
    have hσc_mem : σ c ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ (σ c), hσc_not_S⟩
    exact Finset.card_le_one.1 hcompl_le (σ c) hσc_mem c hc_mem

/-- The odd-permutation coset orbit $\{\sigma \circ u_\pi \mid \sigma \in S_n \setminus A_n\}$
inside $O_{S_n}(u_\pi)$. -/
def anOddCosetOrbit {m n : ℕ} (π : SplittingSetPartition m n) : Set (Fin m → Fin n) :=
  Set.range fun σ : {σ : Equiv.Perm (Fin n) // Equiv.Perm.sign σ = -1} ↦ σ.1 ∘ canonicalTuple π.1

/-- Membership in `anOddCosetOrbit π`. -/
@[simp]
theorem mem_anOddCosetOrbit_iff {m n : ℕ} (π : SplittingSetPartition m n) (u : Fin m → Fin n) :
    u ∈ anOddCosetOrbit π ↔
      ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = -1 ∧ σ ∘ canonicalTuple π.1 = u := by
  simp [anOddCosetOrbit]

/-- When $n \ge 2$ and $\pi$ has $n - 1$ or $n$ blocks, `anOddCosetOrbit π` is a single
$A_n$-orbit (specifically, $O_{A_n}(\tau \circ u_\pi)$ for any odd permutation $\tau \in S_n$). -/
theorem anOddCosetOrbit_eq_anOrbit_swap {m n : ℕ} (hn : 2 ≤ n) (π : SplittingSetPartition m n) :
    anOddCosetOrbit π =
      anOrbit (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ∘ canonicalTuple π.1) := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hτ_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hτ_ne
  ext u
  rw [mem_anOddCosetOrbit_iff, mem_anOrbit_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hστ : σ * τ ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, hσ, hτ_sign]
      decide
    refine ⟨⟨σ * τ, hστ⟩, ?_⟩
    ext x
    simp [τ]
  · rintro ⟨g, rfl⟩
    refine ⟨(g : Equiv.Perm (Fin n)) * τ, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.mem_alternatingGroup.1 g.2, hτ_sign]
      decide
    · ext x
      simp [τ]

/-- **Splitting case of Theorem 6.1**: for $n \ge 2$ and $\pi \in \Pi_{m, n}$ with $n - 1$ or $n$
blocks, `anOrbit (canonicalTuple π.1)` and `anOddCosetOrbit π` are disjoint and their union is
$O_{S_n}(u_\pi)$. -/
theorem disjoint_anOrbit_anOddCosetOrbit {m n : ℕ} (π : SplittingSetPartition m n) :
    Disjoint (anOrbit (canonicalTuple π.1)) (anOddCosetOrbit π) := by
  rw [Set.disjoint_left]
  rintro u ⟨g, rfl⟩ hodd
  obtain ⟨σ, hσ, hcomp⟩ := (mem_anOddCosetOrbit_iff π _).1 hodd
  have hperm : σ⁻¹ * (g : Equiv.Perm (Fin n)) = 1 := by
    refine perm_eq_one_of_comp_canonicalTuple_eq π ?_
    funext x
    have hx : σ (canonicalTuple π.1 x) = (g : Equiv.Perm (Fin n)) (canonicalTuple π.1 x) :=
      congr_fun hcomp x
    dsimp [Equiv.Perm.mul_apply]
    rw [← hx, Equiv.symm_apply_apply]
  have hgeq : (g : Equiv.Perm (Fin n)) = σ := (inv_mul_eq_one.1 hperm).symm
  have h1 := Equiv.Perm.mem_alternatingGroup.1 g.2
  rw [hgeq, hσ] at h1
  exact absurd h1 (by decide)

/-- $O_{S_n}(u_\pi) = O_{A_n}(u_\pi) \cup O_{A_n}^{\mathrm{odd}}(u_\pi)$ for every
$\pi \in \mathrm{SplittingSetPartition}\, m\, n$. -/
theorem snOrbit_eq_union_anOrbit {m n : ℕ} (π : SplittingSetPartition m n) :
    snOrbit (canonicalTuple π.1) = anOrbit (canonicalTuple π.1) ∪ anOddCosetOrbit π := by
  ext u
  rw [Set.mem_union, mem_snOrbit_iff, mem_anOrbit_iff, mem_anOddCosetOrbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    by_cases hσ : σ ∈ alternatingGroup (Fin n)
    · exact Or.inl ⟨⟨σ, hσ⟩, rfl⟩
    · refine Or.inr ⟨σ, ?_, rfl⟩
      have hne1 : Equiv.Perm.sign σ ≠ 1 := fun h1 ↦
        hσ (Equiv.Perm.mem_alternatingGroup.2 h1)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact absurd h1 hne1
      · exact hm1
  · rintro (⟨g, rfl⟩ | ⟨σ, -, rfl⟩)
    · exact ⟨(g : Equiv.Perm (Fin n)), rfl⟩
    · exact ⟨σ, rfl⟩

/-! ### Basis indexing set and dimension formula (Theorems 6.2 & 6.3) -/

/-- Index set for the standard basis of
$\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$ when
$n \ge 2$:
* `Sum.inl π` indexes $X_\pi$ for $\pi \in \Pi_{l+k, n - 2}$ (non-splitting orbits),
* `Sum.inr (π, true)` indexes $X_\pi^+$ and `Sum.inr (π, false)` indexes $X_\pi^-$ for
  $\pi \in \Pi_{l+k, n} \setminus \Pi_{l+k, n - 2}$ (splitting orbits). -/
abbrev AnBasisIndex (m n : ℕ) :=
  RestrictedSetPartition m (n - 2) ⊕ (SplittingSetPartition m n × Bool)

/-- Dimension formula for $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k},
(\mathbb{R}^n)^{\otimes l})$ when $n \ge 2$ (Theorem 6.3):
$\sum_{t=0}^{n-2} \genfrac{\{}{\}}{0pt}{}{l+k}{t} +
2 \genfrac{\{}{\}}{0pt}{}{l+k}{n-1} + 2 \genfrac{\{}{\}}{0pt}{}{l+k}{n}$. -/
def anHomDimension (m n : ℕ) : ℕ :=
  (∑ t ∈ Finset.range (n - 1), m.stirlingSecond t) +
    2 * m.stirlingSecond (n - 1) + 2 * m.stirlingSecond n

/-- Defining equation for `anHomDimension`. -/
theorem anHomDimension_def (m n : ℕ) :
    anHomDimension m n =
      (∑ t ∈ Finset.range (n - 1), m.stirlingSecond t) +
        2 * m.stirlingSecond (n - 1) + 2 * m.stirlingSecond n :=
  rfl

/-- For $2 \le n$, `AnBasisIndex m n` has cardinality `anHomDimension m n` (Theorems 6.2 & 6.3). -/
theorem card_anBasisIndex (m n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (AnBasisIndex m n) = anHomDimension m n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, card_restrictedSetPartition,
    restrictedBellNumber_def, anHomDimension_def]
  have hn1 : n - 2 + 1 = n - 1 := by omega
  rw [hn1]
  have hsplit_card :
      Fintype.card (SplittingSetPartition m n) =
        m.stirlingSecond (n - 1) + m.stirlingSecond n := by
    rw [Fintype.card_subtype]
    have heq :
        Finset.univ.filter (fun π : RestrictedSetPartition m n ↦
          #π.1.parts = n - 1 ∨ #π.1.parts = n) =
        Finset.univ.filter (fun π : RestrictedSetPartition m n ↦ #π.1.parts = n - 1) ∪
          Finset.univ.filter (fun π : RestrictedSetPartition m n ↦ #π.1.parts = n) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hdisj :
        Disjoint
          (Finset.univ.filter (fun π : RestrictedSetPartition m n ↦ #π.1.parts = n - 1))
          (Finset.univ.filter (fun π : RestrictedSetPartition m n ↦ #π.1.parts = n)) := by
      rw [Finset.disjoint_filter]
      intro π _ h1 h2
      omega
    rw [heq, Finset.card_union_of_disjoint hdisj]
    have hcount : ∀ t ≤ n,
        #(Finset.univ.filter (fun π : RestrictedSetPartition m n ↦ #π.1.parts = t)) =
          m.stirlingSecond t := by
      intro t ht
      have hbij :
          #(Finset.univ.filter (fun π : RestrictedSetPartition m n ↦ #π.1.parts = t)) =
            #(Finset.univ.filter (fun π : SetPartition m ↦ #π.parts = t)) := by
        refine Finset.card_bij (fun π _ ↦ π.1)
          (fun π hπ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ π.1, (Finset.mem_filter.1 hπ).2⟩)
          (fun π₁ _ π₂ _ h ↦ Subtype.ext h)
          (fun π hπ ↦ ?_)
        have hpt : #π.parts = t := (Finset.mem_filter.1 hπ).2
        exact ⟨⟨π, hpt ▸ ht⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpt⟩, rfl⟩
      rw [hbij, Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]
    rw [hcount (n - 1) (by omega), hcount n (le_refl n)]
  rw [hsplit_card]
  omega

/-- When $2 \le n$ and $1 \le m$, `Fintype.card (AnBasisIndex m n)` matches the paper's sum
starting at $t = 1$:
$\sum_{t=1}^{n-2} \genfrac{\{}{\}}{0pt}{}{m}{t} +
2 \genfrac{\{}{\}}{0pt}{}{m}{n-1} + 2 \genfrac{\{}{\}}{0pt}{}{m}{n}$. -/
theorem card_anBasisIndex_pos (m n : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Fintype.card (AnBasisIndex m n) =
      (∑ t ∈ Finset.Icc 1 (n - 2), m.stirlingSecond t) +
        2 * m.stirlingSecond (n - 1) + 2 * m.stirlingSecond n := by
  rw [card_anBasisIndex m n hn, anHomDimension_def]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  rw [hn1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ (n - 2)),
    Nat.stirlingSecond_succ_zero, zero_add]
  rfl

end Papers.arxiv_2301_10152
