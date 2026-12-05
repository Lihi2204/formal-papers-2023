module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adlifard, Sh. Niknejad, R. Nikandish,
   "Metric dimension in a prime ideal sum graph of a commutative ring", arXiv:2303.05931v1,
   https://arxiv.org/abs/2303.05931v1, DOI: https://doi.org/10.1142/s0219498825501300. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.PrincipalIdealDomain
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension

/-!
# Core Definitions and Structural Lemmas for Prime Ideal Sum Graphs

This module defines the prime ideal sum graph `PIS(R)` of a commutative unital ring `R`,
its finite-metric-dimension predicate, ring-isomorphism invariance, the order isomorphism
between ideals of a finite direct product and tuples of factor ideals, general metric-dimension
counting and twin-partition lower bounds (Remark 3.1 of the paper), and ideal-structure lemmas
for rings with a unique non-trivial ideal and Artinian local principal ideal rings.
-/

namespace Papers.arxiv_2303_05931

public section

open SimpleGraph

/-! ### Prime ideal sum graph and metric dimension -/

/-- The type of non-trivial (i.e., nonzero proper) ideals of a commutative ring `R`,
denoted `A(R)^*` or `V(PIS(R))` in the paper. -/
abbrev NonTrivialIdeal (R : Type*) [CommRing R] : Type _ :=
  {I : Ideal R // I ≠ ⊥ ∧ I ≠ ⊤}

/-- The prime ideal sum graph `PIS(R)` of a commutative unital ring `R`: vertices are
non-trivial ideals of `R`, and distinct vertices `I, J` are adjacent if and only if
`I ⊔ J` is a prime ideal of `R`. -/
def primeIdealSumGraph (R : Type*) [CommRing R] : SimpleGraph (NonTrivialIdeal R) where
  Adj I J := I ≠ J ∧ (I.1 ⊔ J.1).IsPrime
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [sup_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `primeIdealSumGraph`. -/
theorem primeIdealSumGraph_def (R : Type*) [CommRing R] (I J : NonTrivialIdeal R) :
    (primeIdealSumGraph R).Adj I J ↔ I ≠ J ∧ (I.1 ⊔ J.1).IsPrime := Iff.rfl

/-- Characterization of adjacency in `primeIdealSumGraph`. -/
@[simp] theorem primeIdealSumGraph_adj {R : Type*} [CommRing R]
    {I J : NonTrivialIdeal R} :
    (primeIdealSumGraph R).Adj I J ↔ I ≠ J ∧ (I.1 ⊔ J.1).IsPrime := Iff.rfl

/-- A simple graph has finite metric dimension if it admits a finite metric generator
(resolving set). -/
def HasFiniteMetricDim {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, G.IsMetricGenerator (S : Set V)

/-- Definitional expansion of `HasFiniteMetricDim`. -/
theorem hasFiniteMetricDim_def {V : Type*} (G : SimpleGraph V) :
    HasFiniteMetricDim G ↔ ∃ S : Finset V, G.IsMetricGenerator (S : Set V) := Iff.rfl

/-- Every simple graph on a finite vertex type has finite metric dimension. -/
theorem hasFiniteMetricDim_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasFiniteMetricDim G := by
  have := Fintype.ofFinite V
  refine ⟨Finset.univ, ?_⟩
  rw [Finset.coe_univ]
  exact G.isMetricGenerator_univ

private lemma ideal_map_symm_map {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal R) : Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) = I := by
  simp [Ideal.map_map]

private lemma ideal_map_map_symm {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (J : Ideal S) : Ideal.map e.toRingHom (Ideal.map e.symm.toRingHom J) = J := by
  simp [Ideal.map_map]

/-- A ring isomorphism induces a graph isomorphism between prime ideal sum graphs. -/
def ringEquivPrimeIdealSumGraphIso {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    primeIdealSumGraph R ≃g primeIdealSumGraph S where
  toFun I :=
    ⟨Ideal.map e.toRingHom I.1,
      fun h ↦ I.2.1 <| by
        have h1 := congrArg (Ideal.map e.symm.toRingHom) h
        rwa [ideal_map_symm_map, Ideal.map_bot] at h1,
      fun h ↦ I.2.2 <| by
        have h1 := congrArg (Ideal.map e.symm.toRingHom) h
        rwa [ideal_map_symm_map, Ideal.map_top] at h1⟩
  invFun J :=
    ⟨Ideal.map e.symm.toRingHom J.1,
      fun h ↦ J.2.1 <| by
        have h1 := congrArg (Ideal.map e.toRingHom) h
        rwa [ideal_map_map_symm, Ideal.map_bot] at h1,
      fun h ↦ J.2.2 <| by
        have h1 := congrArg (Ideal.map e.toRingHom) h
        rwa [ideal_map_map_symm, Ideal.map_top] at h1⟩
  left_inv I := Subtype.ext (ideal_map_symm_map e I.1)
  right_inv J := Subtype.ext (ideal_map_map_symm e J.1)
  map_rel_iff' {I J} := by
    simp only [primeIdealSumGraph_adj, ne_eq]
    constructor
    · rintro ⟨hne, hprime⟩
      change (Ideal.map e.toRingHom I.1 ⊔ Ideal.map e.toRingHom J.1).IsPrime at hprime
      refine ⟨fun h ↦ hne (by subst h; rfl), ?_⟩
      rw [← Ideal.map_sup] at hprime
      have hpre := Ideal.comap_isPrime e.toRingHom (Ideal.map e.toRingHom (I.1 ⊔ J.1))
      have heq : Ideal.comap e.toRingHom (Ideal.map e.toRingHom (I.1 ⊔ J.1)) = I.1 ⊔ J.1 := by
        ext x
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
        exact ⟨fun ⟨a, ha, hax⟩ ↦ (e.injective hax) ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rwa [heq] at hpre
    · rintro ⟨hne, hprime⟩
      refine ⟨fun h ↦ hne <| Subtype.ext ?_, ?_⟩
      · have h1 := congrArg (fun K : NonTrivialIdeal S ↦ Ideal.map e.symm.toRingHom K.1) h
        simpa [ideal_map_symm_map] using h1
      · change (Ideal.map e.toRingHom I.1 ⊔ Ideal.map e.toRingHom J.1).IsPrime
        rw [← Ideal.map_sup]
        have hcomap : Ideal.map e.toRingHom (I.1 ⊔ J.1) =
            Ideal.comap e.symm.toRingHom (I.1 ⊔ J.1) := by
          ext y
          rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective, Ideal.mem_comap]
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx, fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
        rw [hcomap]
        exact Ideal.comap_isPrime e.symm.toRingHom (I.1 ⊔ J.1)

/-- Isomorphic commutative rings have prime ideal sum graphs with equal metric dimension. -/
theorem metricDim_primeIdealSumGraph_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    (primeIdealSumGraph R).metricDim = (primeIdealSumGraph S).metricDim :=
  (ringEquivPrimeIdealSumGraphIso e).metricDim_eq

/-- Isomorphic commutative rings have the same finite-metric-dimension property for `PIS`. -/
theorem hasFiniteMetricDim_primeIdealSumGraph_congr {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) :
    HasFiniteMetricDim (primeIdealSumGraph R) ↔ HasFiniteMetricDim (primeIdealSumGraph S) := by
  let iso := ringEquivPrimeIdealSumGraphIso e
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W.map iso.toEquiv.toEmbedding, ?_⟩
    rw [Finset.coe_map]
    exact iso.isMetricGenerator_iff.mpr hW
  · rintro ⟨W, hW⟩
    refine ⟨W.map iso.symm.toEquiv.toEmbedding, ?_⟩
    rw [Finset.coe_map]
    exact iso.symm.isMetricGenerator_iff.mpr hW

/-- Ring isomorphisms preserve the cardinality of `NonTrivialIdeal`. -/
theorem card_nonTrivialIdeal_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Nat.card (NonTrivialIdeal R) = Nat.card (NonTrivialIdeal S) :=
  Nat.card_congr (ringEquivPrimeIdealSumGraphIso e).toEquiv

/-! ### Ideals and prime ideals in finite direct products of commutative rings -/

section PiIdeals

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Type*) [∀ i, CommRing (F i)]

/-- Projection of an ideal of `∀ i, F i` to the `i`-th factor via `Pi.single`. -/
private def piIdealProj (I : Ideal (∀ i, F i)) (i : ι) : Ideal (F i) where
  carrier := {x : F i | Pi.single i x ∈ I}
  add_mem' hx hy := by
    change Pi.single i (_ + _) ∈ I
    rw [Pi.single_add]
    exact I.add_mem hx hy
  zero_mem' := by
    change Pi.single i (0 : F i) ∈ I
    simp
  smul_mem' r x hx := by
    change Pi.single i (r * x) ∈ I
    have hmul : Pi.single i (r * x) = Pi.single i r * Pi.single i x := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hmul]
    exact I.mul_mem_left _ hx

/-- Product of a family of ideals in `∀ i, F i`. -/
private def piIdealMk (f : ∀ i, Ideal (F i)) : Ideal (∀ i, F i) where
  carrier := {x : ∀ i, F i | ∀ i, x i ∈ f i}
  add_mem' hx hy i := (f i).add_mem (hx i) (hy i)
  zero_mem' i := (f i).zero_mem
  smul_mem' r _x hx i := (f i).mul_mem_left (r i) (hx i)

/-- Order isomorphism between ideals of a finite direct product `∀ i, F i` and
tuples of ideals `∀ i, Ideal (F i)`. -/
def piIdealEquiv : Ideal (∀ i, F i) ≃o ∀ i, Ideal (F i) where
  toFun := piIdealProj F
  invFun := piIdealMk F
  left_inv I := by
    ext x
    change (∀ i, Pi.single i (x i) ∈ I) ↔ x ∈ I
    constructor
    · intro h
      have hx : x = ∑ i : ι, Pi.single i (x i) := by ext j; simp
      rw [hx]
      exact I.sum_mem fun i _ ↦ h i
    · intro hx i
      have hmul : Pi.single i (x i) = Pi.single i (1 : F i) * x := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hmul]
      exact I.mul_mem_left _ hx
  right_inv f := by
    ext i x
    change (∀ j, Pi.single i x j ∈ f j) ↔ x ∈ f i
    constructor
    · intro h; simpa using h i
    · intro hx j
      by_cases hj : j = i
      · subst hj; simpa using hx
      · simp [hj]
  map_rel_iff' {I J} := by
    constructor
    · intro h x hx
      have hsum : x = ∑ i : ι, Pi.single i (x i) := by ext j; simp
      rw [hsum]
      refine J.sum_mem fun i _ ↦ h i ?_
      change Pi.single i (x i) ∈ I
      have hmul : Pi.single i (x i) = Pi.single i (1 : F i) * x := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hmul]
      exact I.mul_mem_left _ hx
    · intro h i x hx
      exact h hx

/-- Membership in `piIdealEquiv F I i`. -/
@[simp] theorem mem_piIdealEquiv {I : Ideal (∀ i, F i)} {i : ι} {x : F i} :
    x ∈ piIdealEquiv F I i ↔ Pi.single i x ∈ I := Iff.rfl

/-- Membership in `(piIdealEquiv F).symm f`. -/
@[simp] theorem mem_piIdealEquiv_symm {f : ∀ i, Ideal (F i)} {x : ∀ i, F i} :
    x ∈ (piIdealEquiv F).symm f ↔ ∀ i, x i ∈ f i := Iff.rfl

/-- Coordinatewise characterization of prime ideals in a finite direct product of rings. -/
theorem piIdeal_isPrime_iff {I : Ideal (∀ i, F i)} :
    I.IsPrime ↔ ∃ k : ι, (piIdealEquiv F I k).IsPrime ∧ ∀ j, j ≠ k → piIdealEquiv F I j = ⊤ := by
  constructor
  · intro hI
    have hne : piIdealEquiv F I ≠ ⊤ := fun htop ↦
      hI.ne_top ((piIdealEquiv F).injective (by simpa using htop))
    have hex : ∃ k : ι, piIdealEquiv F I k ≠ ⊤ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ⟨hk, fun {a b} hab ↦ ?_⟩, fun j hj ↦ ?_⟩
    · have hprod : Pi.single k a * Pi.single k b ∈ I := by
        have hmul : Pi.single k a * Pi.single k b = Pi.single k (a * b) := by
          ext i
          by_cases hi : i = k
          · subst hi; simp
          · simp [hi]
        rw [hmul]
        exact hab
      exact hI.mem_or_mem hprod
    · rw [Ideal.eq_top_iff_one]
      have hzero : Pi.single k (1 : F k) * Pi.single j (1 : F j) = 0 := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [hj.symm]
        · simp [hik]
      have hmem : Pi.single k (1 : F k) * Pi.single j (1 : F j) ∈ I := by
        rw [hzero]; exact I.zero_mem
      rcases hI.mem_or_mem hmem with hk1 | hj1
      · exfalso
        exact hk ((Ideal.eq_top_iff_one _).mpr hk1)
      · exact hj1
  · rintro ⟨k, hk, htop⟩
    have hcomap : I = Ideal.comap (Pi.evalRingHom F k) (piIdealEquiv F I k) := by
      ext x
      have hsymm : x ∈ I ↔ ∀ i, x i ∈ piIdealEquiv F I i := by
        conv_lhs => rw [← (piIdealEquiv F).symm_apply_apply I]
        rfl
      rw [hsymm, Ideal.mem_comap, Pi.evalRingHom_apply]
      refine ⟨fun h ↦ h k, fun hx j ↦ ?_⟩
      by_cases hj : j = k
      · subst hj; exact hx
      · rw [htop j hj]; trivial
    rw [hcomap]
    exact Ideal.comap_isPrime (Pi.evalRingHom F k) (piIdealEquiv F I k)

/-- Coordinatewise characterization of `(piIdealEquiv F).symm f` being prime. -/
theorem piIdealEquiv_symm_isPrime_iff {f : ∀ i, Ideal (F i)} :
    ((piIdealEquiv F).symm f).IsPrime ↔ ∃ k : ι, (f k).IsPrime ∧ ∀ j, j ≠ k → f j = ⊤ := by
  rw [piIdeal_isPrime_iff]
  simp

/-- Equivalence between `NonTrivialIdeal (∀ i, F i)` and non-trivial tuples of ideals. -/
def piNonTrivialIdealEquiv :
    NonTrivialIdeal (∀ i, F i) ≃ {f : ∀ i, Ideal (F i) // f ≠ ⊥ ∧ f ≠ ⊤} where
  toFun I :=
    ⟨piIdealEquiv F I.1,
      fun h ↦ I.2.1 ((piIdealEquiv F).injective (by simpa using h)),
      fun h ↦ I.2.2 ((piIdealEquiv F).injective (by simpa using h))⟩
  invFun f :=
    ⟨(piIdealEquiv F).symm f.1,
      fun h ↦ f.2.1 ((piIdealEquiv F).symm.injective (by simpa using h)),
      fun h ↦ f.2.2 ((piIdealEquiv F).symm.injective (by simpa using h))⟩
  left_inv I := Subtype.ext ((piIdealEquiv F).symm_apply_apply I.1)
  right_inv f := Subtype.ext ((piIdealEquiv F).apply_symm_apply f.1)

/-- Coordinatewise adjacency in `primeIdealSumGraph (∀ i, F i)`. -/
theorem pi_primeIdealSumGraph_adj_iff (I J : NonTrivialIdeal (∀ i, F i)) :
    (primeIdealSumGraph (∀ i, F i)).Adj I J ↔
      I ≠ J ∧ ∃ k : ι,
        (piIdealEquiv F I.1 k ⊔ piIdealEquiv F J.1 k).IsPrime ∧
        ∀ j, j ≠ k → piIdealEquiv F I.1 j ⊔ piIdealEquiv F J.1 j = ⊤ := by
  rw [primeIdealSumGraph_adj, piIdeal_isPrime_iff]
  simp only [map_sup, Pi.sup_apply]

end PiIdeals

/-! ### Graph-theoretic distance, counting, and twin-partition lower bounds -/

section GraphTools

variable {V : Type*}

/-- Extended distance equals `1` if and only if vertices are adjacent. -/
theorem edist_eq_one_iff_adj (G : SimpleGraph V) {u v : V} :
    G.edist u v = 1 ↔ G.Adj u v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top 1)
    have hlen : p.length = 1 := by
      have : (p.length : ℕ∞) = 1 := hp.trans h
      exact_mod_cast this
    cases p with
    | nil => simp at hlen
    | cons hadj q =>
      cases q with
      | nil => exact hadj
      | cons _ _ => simp at hlen
  · intro h
    refine le_antisymm ?_ (Order.one_le_iff_pos.mpr (edist_pos_of_ne h.ne))
    exact (G.edist_le (SimpleGraph.Walk.cons h .nil)).trans (by simp)

/-- If `u` and `v` share a common neighbor, their extended distance is at most `2`. -/
theorem edist_le_two_of_exists_adj (G : SimpleGraph V) {u v w : V}
    (hu : G.Adj u w) (hv : G.Adj w v) : G.edist u v ≤ 2 :=
  (G.edist_le (SimpleGraph.Walk.cons hu (SimpleGraph.Walk.cons hv .nil))).trans (by simp)

/-- If `G.edist u v ≤ 2` and `u ≠ v` are non-adjacent, then `G.edist u v = 2`. -/
theorem edist_eq_two_of_not_adj (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hnadj : ¬G.Adj u v) (hle : G.edist u v ≤ 2) :
    G.edist u v = 2 := by
  have hntop : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle
  have hne0 : (G.edist u v).toNat ≠ 0 := by
    intro h0
    have hbot : G.edist u v = 0 := by rw [← ENat.natCast_toNat hntop, h0]; rfl
    exact hne (edist_eq_zero_iff.mp hbot)
  have hne1 : (G.edist u v).toNat ≠ 1 := by
    intro h1
    have hone : G.edist u v = 1 := by rw [← ENat.natCast_toNat hntop, h1]; rfl
    exact hnadj ((edist_eq_one_iff_adj G).mp hone)
  have hle2 : (G.edist u v).toNat ≤ 2 := by
    have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top 2)
    simpa using this
  have h2 : (G.edist u v).toNat = 2 := by omega
  rw [← ENat.natCast_toNat hntop, h2]
  rfl

/-- General pigeonhole bound for resolving sets: if `S` is a metric generator of `G`,
`W₀ ⊆ S`, every `w ∈ S \ W₀` has constant extended distance to all vertices in `U \ S`,
and every `u ∈ U \ S` and `w ∈ W₀` satisfy `G.edist w u ≤ d` (with `d : ℕ`), then
`(U \ S).card ≤ d ^ W₀.card`. -/
theorem card_sdiff_le_pow_of_isMetricGenerator [DecidableEq V]
    {G : SimpleGraph V} {S W₀ U : Finset V}
    (hS : G.IsMetricGenerator (S : Set V))
    (hW₀ : W₀ ⊆ S)
    (hconst : ∀ w ∈ S \ W₀, ∀ x ∈ U \ S, ∀ y ∈ U \ S, G.edist w x = G.edist w y)
    {d : ℕ}
    (hd : ∀ w ∈ W₀, ∀ x ∈ U \ S, G.edist w x ≤ d) :
    (U \ S).card ≤ d ^ W₀.card := by
  classical
  let φ : {x // x ∈ U \ S} → ({w // w ∈ W₀} → Fin d) := fun x w ↦
    let hne : w.1 ≠ x.1 := fun heq ↦ (Finset.mem_sdiff.mp x.2).2 (heq ▸ hW₀ w.2)
    let hpos : 0 < G.edist w.1 x.1 := edist_pos_of_ne hne
    let hle : G.edist w.1 x.1 ≤ d := hd w.1 w.2 x.1 x.2
    let hntop : G.edist w.1 x.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle
    ⟨(G.edist w.1 x.1).toNat - 1, by
      have h1 : 1 ≤ (G.edist w.1 x.1).toNat := by
        have := ENat.toNat_le_toNat (Order.one_le_iff_pos.mpr hpos) hntop
        simpa using this
      have h2 : (G.edist w.1 x.1).toNat ≤ d := by
        have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top d)
        simpa using this
      omega⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    apply (G.isMetricGenerator_iff (S : Set V)).mp hS
    intro w hw
    by_cases hw₀ : w ∈ W₀
    · have hval' : (G.edist w x.1).toNat - 1 = (G.edist w y.1).toNat - 1 :=
        congrArg Fin.val (congrFun hxy ⟨w, hw₀⟩)
      have hxne : w ≠ x.1 := fun heq ↦ (Finset.mem_sdiff.mp x.2).2 (heq ▸ hw)
      have hyne : w ≠ y.1 := fun heq ↦ (Finset.mem_sdiff.mp y.2).2 (heq ▸ hw)
      have hxle : G.edist w x.1 ≤ d := hd w hw₀ x.1 x.2
      have hyle : G.edist w y.1 ≤ d := hd w hw₀ y.1 y.2
      have hxtop : G.edist w x.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hxle
      have hytop : G.edist w y.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hyle
      have hx1 : 1 ≤ (G.edist w x.1).toNat := by
        have := ENat.toNat_le_toNat (Order.one_le_iff_pos.mpr (edist_pos_of_ne hxne)) hxtop
        simpa using this
      have hy1 : 1 ≤ (G.edist w y.1).toNat := by
        have := ENat.toNat_le_toNat (Order.one_le_iff_pos.mpr (edist_pos_of_ne hyne)) hytop
        simpa using this
      have hnat : (G.edist w x.1).toNat = (G.edist w y.1).toNat := by omega
      rw [← ENat.natCast_toNat hxtop, ← ENat.natCast_toNat hytop, hnat]
    · exact hconst w (Finset.mem_sdiff.mpr ⟨hw, hw₀⟩) x.1 x.2 y.1 y.2
  have hcard := Fintype.card_le_of_injective φ hinj
  simpa [Fintype.card_coe, Fintype.card_fun] using hcard

/-- Two vertices with identical open neighborhoods have equal extended distances to every
third vertex. -/
theorem edist_eq_of_adj_iff (G : SimpleGraph V) {x y w : V}
    (htwin : ∀ z, G.Adj x z ↔ G.Adj y z) (hwx : w ≠ x) (hwy : w ≠ y) :
    G.edist w x = G.edist w y := by
  have hle : ∀ {a b : V}, (∀ z, G.Adj a z ↔ G.Adj b z) → w ≠ a → G.edist w b ≤ G.edist w a := by
    intro a b hab hwa
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    cases hp : p.reverse with
    | nil => exact (hwa rfl).elim
    | cons hadj q =>
      have hadj' : G.Adj b _ := (hab _).mp hadj
      have hlen : (SimpleGraph.Walk.cons hadj' q).reverse.length = p.length := by
        have hrev : p.reverse.length = (SimpleGraph.Walk.cons hadj q).length :=
          congrArg SimpleGraph.Walk.length hp
        rw [SimpleGraph.Walk.length_reverse] at hrev ⊢
        simp [hrev]
      exact (G.edist_le (SimpleGraph.Walk.cons hadj' q).reverse).trans_eq
        (congrArg (Nat.cast : ℕ → ℕ∞) hlen)
  exact le_antisymm (hle (fun z ↦ (htwin z).symm) hwy) (hle htwin hwx)

/-- In any metric generator `S` of `G`, each twin-neighborhood fiber has at most one vertex
outside `S`. -/
theorem card_fiber_sdiff_le_one_of_twin [Fintype V] [DecidableEq V] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph V) (f : V → ι)
    (htwin : ∀ x y, f x = f y → ∀ z, G.Adj x z ↔ G.Adj y z)
    {S : Finset V} (hS : G.IsMetricGenerator (S : Set V)) (c : ι) :
    (Finset.univ.filter (fun v ↦ f v = c) \ S).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  apply (G.isMetricGenerator_iff (S : Set V)).mp hS
  intro w hw
  have hwx : w ≠ x := fun h ↦ hx.2 (h ▸ hw)
  have hwy : w ≠ y := fun h ↦ hy.2 (h ▸ hw)
  exact edist_eq_of_adj_iff G (htwin x y (hx.1.trans hy.1.symm)) hwx hwy

/-- **Remark 3.1** (`\label{isomorphisms}`): If `V(G)` is partitioned into `k` classes
such that any two vertices in the same class have the same open neighborhood, then
`dim_M(G) ≥ |V(G)| - k`. -/
theorem remark_3_1_metricDim_ge_card_sub [Fintype V] {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (f : V → ι)
    (htwin : ∀ x y, f x = f y → ∀ z, G.Adj x z ↔ G.Adj y z) :
    Fintype.card V - Fintype.card ι ≤ G.metricDim := by
  classical
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
  rw [← hScard]
  have hcompl : (Finset.univ \ S).card ≤ Fintype.card ι := by
    have hunion : Finset.univ \ S =
        Finset.univ.biUnion (fun c : ι ↦ Finset.univ.filter (fun v ↦ f v = c) \ S) := by
      ext v; simp
    rw [hunion]
    calc (Finset.univ.biUnion (fun c : ι ↦ Finset.univ.filter (fun v ↦ f v = c) \ S)).card
        ≤ ∑ c : ι, (Finset.univ.filter (fun v ↦ f v = c) \ S).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : ι, 1 :=
          Finset.sum_le_sum fun c _ ↦ card_fiber_sdiff_le_one_of_twin G f htwin hS c
      _ = Fintype.card ι := by simp
  have hsub : (Finset.univ \ S).card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff]; simp
  omega

/-- Exact excess formula for twin partitions: if `C : Finset ι` indexes a set of twin
classes covering `V`, then for any metric generator `S`,
`S.card + C.card = Fintype.card V + ∑ c ∈ C, (if fiber c ⊆ S then 1 else 0)`. -/
theorem card_add_card_classes_eq_of_twin [Fintype V] [DecidableEq V] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph V) (f : V → ι) (C : Finset ι)
    (hC : ∀ v : V, f v ∈ C)
    (htwin : ∀ x y, f x = f y → ∀ z, G.Adj x z ↔ G.Adj y z)
    {S : Finset V} (hS : G.IsMetricGenerator (S : Set V)) :
    S.card + C.card =
      Fintype.card V + ∑ c ∈ C, if Finset.univ.filter (fun v ↦ f v = c) ⊆ S then 1 else 0 := by
  have hdisj : (C : Set ι).PairwiseDisjoint
      (fun c ↦ Finset.univ.filter (fun v ↦ f v = c) \ S) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.1.symm.trans hv₂.1)
  have hunion : Finset.univ \ S =
      C.biUnion (fun c ↦ Finset.univ.filter (fun v ↦ f v = c) \ S) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hv ↦ ⟨f v, hC v, rfl, hv⟩, fun ⟨_, _, _, hv⟩ ↦ hv⟩
  have hcompl_eq : (Finset.univ \ S).card =
      ∑ c ∈ C, (Finset.univ.filter (fun v ↦ f v = c) \ S).card := by
    rw [hunion, Finset.card_biUnion hdisj]
  have hterm : ∀ c ∈ C,
      (Finset.univ.filter (fun v ↦ f v = c) \ S).card +
        (if Finset.univ.filter (fun v ↦ f v = c) ⊆ S then 1 else 0) = 1 := by
    intro c _
    have hle1 := card_fiber_sdiff_le_one_of_twin G f htwin hS c
    by_cases hsub : Finset.univ.filter (fun v ↦ f v = c) ⊆ S
    · simp [hsub, Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    · simp only [hsub, ↓reduceIte, add_zero]
      have hpos : 0 < (Finset.univ.filter (fun v ↦ f v = c) \ S).card := by
        rw [Finset.card_pos, Finset.sdiff_nonempty]
        exact hsub
      omega
  have hsum :
      (∑ c ∈ C, (Finset.univ.filter (fun v ↦ f v = c) \ S).card) +
        (∑ c ∈ C, if Finset.univ.filter (fun v ↦ f v = c) ⊆ S then 1 else 0) = C.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ c ∈ C, ((Finset.univ.filter (fun v ↦ f v = c) \ S).card +
            if Finset.univ.filter (fun v ↦ f v = c) ⊆ S then 1 else 0)
        = ∑ _c ∈ C, 1 := Finset.sum_congr rfl hterm
      _ = C.card := by simp
  have hS_le : S.card ≤ Fintype.card V := S.card_le_univ
  have hdiff : (Finset.univ \ S).card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff]; simp
  omega

end GraphTools

/-! ### Rings with a unique non-trivial ideal and Artinian local PIRs -/

section RingStructure

/-- A commutative ring has a unique non-trivial (nonzero proper) ideal. -/
def HasUniqueNonTrivialIdeal (R : Type*) [CommRing R] : Prop :=
  ∃! I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤

/-- Definitional expansion of `HasUniqueNonTrivialIdeal`. -/
theorem hasUniqueNonTrivialIdeal_def (R : Type*) [CommRing R] :
    HasUniqueNonTrivialIdeal R ↔ ∃! I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤ := Iff.rfl

/-- A ring with a unique non-trivial ideal is nontrivial. -/
theorem HasUniqueNonTrivialIdeal.nontrivial {R : Type*} [CommRing R]
    (h : HasUniqueNonTrivialIdeal R) : Nontrivial R := by
  obtain ⟨m, ⟨_, hm1⟩, _⟩ := h
  exact ⟨⟨0, 1, fun h01 ↦ (Ideal.ne_top_iff_one m).mp hm1 (h01 ▸ m.zero_mem)⟩⟩

/-- A ring with a unique non-trivial ideal is a local ring. -/
theorem HasUniqueNonTrivialIdeal.isLocalRing {R : Type*} [CommRing R]
    (h : HasUniqueNonTrivialIdeal R) : IsLocalRing R := by
  have := h.nontrivial
  obtain ⟨m, ⟨hm0, hm1⟩, huniq⟩ := h
  refine IsLocalRing.of_unique_max_ideal ⟨m, ⟨hm1, fun J hJ ↦ ?_⟩, fun J hJ ↦ ?_⟩
  · by_cases hJtop : J = ⊤
    · exact hJtop
    · have hJ0 : J ≠ ⊥ := fun h0 ↦ hm0 (le_antisymm (h0 ▸ hJ.le) bot_le)
      exact (hJ.ne (huniq J ⟨hJ0, hJtop⟩).symm).elim
  · have hJ0 : J ≠ ⊥ := by
      intro h0
      have hbotmax : (⊥ : Ideal R).IsMaximal := h0 ▸ hJ
      exact hm0 (hbotmax.eq_of_le hm1 bot_le).symm
    exact huniq J ⟨hJ0, hJ.ne_top⟩

/-- In a ring with a unique non-trivial ideal, the maximal ideal is nonzero. -/
theorem HasUniqueNonTrivialIdeal.maximalIdeal_ne_bot {R : Type*} [CommRing R] [IsLocalRing R]
    (h : HasUniqueNonTrivialIdeal R) :
    IsLocalRing.maximalIdeal R ≠ ⊥ := by
  obtain ⟨m, ⟨hm0, hm1⟩, huniq⟩ := h
  have hmax : IsLocalRing.maximalIdeal R = m := by
    have hne : IsLocalRing.maximalIdeal R ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    have hmle : m ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hm1
    have h0 : IsLocalRing.maximalIdeal R ≠ ⊥ := fun hbot ↦ hm0 (le_antisymm (hbot ▸ hmle) bot_le)
    exact huniq _ ⟨h0, hne⟩
  rw [hmax]
  exact hm0

/-- In a ring with a unique non-trivial ideal, every ideal is `⊥`, `maximalIdeal R`, or `⊤`. -/
theorem HasUniqueNonTrivialIdeal.ideal_trichotomy {R : Type*} [CommRing R] [IsLocalRing R]
    (h : HasUniqueNonTrivialIdeal R) (I : Ideal R) :
    I = ⊥ ∨ I = IsLocalRing.maximalIdeal R ∨ I = ⊤ := by
  have hmne : IsLocalRing.maximalIdeal R ≠ ⊥ := h.maximalIdeal_ne_bot
  obtain ⟨m, ⟨_, _⟩, huniq⟩ := h
  have hmax : IsLocalRing.maximalIdeal R = m :=
    huniq _ ⟨hmne, (IsLocalRing.maximalIdeal.isMaximal R).ne_top⟩
  rw [hmax]
  by_cases h0 : I = ⊥
  · exact Or.inl h0
  · by_cases h1 : I = ⊤
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl (huniq I ⟨h0, h1⟩))

/-- In a ring with a unique non-trivial ideal, the unique prime ideal is `maximalIdeal R`. -/
theorem HasUniqueNonTrivialIdeal.isPrime_iff_eq_maximalIdeal {R : Type*} [CommRing R]
    [IsLocalRing R] (h : HasUniqueNonTrivialIdeal R) (P : Ideal R) :
    P.IsPrime ↔ P = IsLocalRing.maximalIdeal R := by
  constructor
  · intro hP
    rcases h.ideal_trichotomy P with rfl | rfl | rfl
    · exfalso
      have hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab ↦ by
        have hmem : a * b ∈ (⊥ : Ideal R) := Ideal.mem_bot.mpr hab
        simpa [Ideal.mem_bot] using hP.mem_or_mem hmem
      have hm0 : IsLocalRing.maximalIdeal R ≠ ⊥ := h.maximalIdeal_ne_bot
      obtain ⟨x, hxm, hx0⟩ : ∃ x ∈ IsLocalRing.maximalIdeal R, x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm0 (le_antisymm (fun x hx ↦ Ideal.mem_bot.mpr (hall x hx)) bot_le)
      have hspan_eq : ∀ y ∈ IsLocalRing.maximalIdeal R, y ≠ 0 →
          Ideal.span ({y} : Set R) = IsLocalRing.maximalIdeal R := by
        intro y hym hy0
        rcases h.ideal_trichotomy (Ideal.span {y}) with hbot | hm | htop
        · exact (hy0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton y)))).elim
        · exact hm
        · exfalso
          have hle : Ideal.span ({y} : Set R) ≤ IsLocalRing.maximalIdeal R :=
            (Ideal.span_singleton_le_iff_mem _).mpr hym
          rw [htop] at hle
          exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle)
      have hx2_ne : x * x ≠ 0 := fun h0 ↦ (hdom x x h0).elim hx0 hx0
      have hspan_x2 := hspan_eq (x * x) ((IsLocalRing.maximalIdeal R).mul_mem_left x hxm) hx2_ne
      have hx_in : x ∈ Ideal.span ({x * x} : Set R) := hspan_x2 ▸ hxm
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx_in
      have hfac : x * (1 - x * r) = 0 := by
        calc x * (1 - x * r) = x - x * x * r := by ring
          _ = 0 := sub_eq_zero.mpr hr
      rcases hdom x (1 - x * r) hfac with hx0' | h1xr
      · exact hx0 hx0'
      · have h1 : (1 : R) = x * r := eq_of_sub_eq_zero h1xr
        have h1m : (1 : R) ∈ IsLocalRing.maximalIdeal R :=
          h1 ▸ (IsLocalRing.maximalIdeal R).mul_mem_right r hxm
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1m)
    · rfl
    · exact (hP.ne_top rfl).elim
  · rintro rfl
    exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime

/-- A ring with a unique non-trivial ideal has only finitely many ideals. -/
theorem HasUniqueNonTrivialIdeal.finite_ideal {R : Type*} [CommRing R]
    (h : HasUniqueNonTrivialIdeal R) : Finite (Ideal R) := by
  have := h.isLocalRing
  refine Finite.of_surjective (fun b : Fin 3 ↦ match b with
    | ⟨0, _⟩ => (⊥ : Ideal R)
    | ⟨1, _⟩ => IsLocalRing.maximalIdeal R
    | ⟨2, _⟩ => (⊤ : Ideal R)) ?_
  intro I
  rcases h.ideal_trichotomy I with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- `HasUniqueNonTrivialIdeal R` is equivalent to `Nat.card (NonTrivialIdeal R) = 1`. -/
theorem hasUniqueNonTrivialIdeal_iff_card_eq_one {R : Type*} [CommRing R] :
    HasUniqueNonTrivialIdeal R ↔ Nat.card (NonTrivialIdeal R) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨m, hm, huniq⟩
    exact ⟨⟨fun a b ↦ Subtype.ext ((huniq a.1 a.2).trans (huniq b.1 b.2).symm)⟩, ⟨⟨m, hm⟩⟩⟩
  · rintro ⟨hsub, ⟨⟨m, hm⟩⟩⟩
    exact ⟨m, hm, fun I hI ↦ congrArg Subtype.val (hsub.elim ⟨I, hI⟩ ⟨m, hm⟩)⟩

/-- In an Artinian local ring, the unique prime ideal is `IsLocalRing.maximalIdeal R`. -/
theorem isPrime_iff_eq_maximalIdeal_of_isArtinianRing_local {R : Type*} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] (P : Ideal R) :
    P.IsPrime ↔ P = IsLocalRing.maximalIdeal R := by
  constructor
  · intro hP
    exact IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime P)
  · rintro rfl
    exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime

/-- In an Artinian local principal ideal ring, every nonzero ideal is a power of the
maximal ideal. -/
theorem exists_eq_maximalIdeal_pow_of_isArtinianRing_local_pir {R : Type*} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] [IsPrincipalIdealRing R]
    {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ k : ℕ, I = IsLocalRing.maximalIdeal R ^ k := by
  have : IsNoetherianRing R := inferInstance
  obtain ⟨e, he⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).mp inferInstance
  have hle_ex : ∃ k : ℕ, k ≤ e ∧ I ≤ IsLocalRing.maximalIdeal R ^ k ∧
      ¬ I ≤ IsLocalRing.maximalIdeal R ^ (k + 1) := by
    have h0 : I ≤ IsLocalRing.maximalIdeal R ^ 0 := by simp [Ideal.one_eq_top]
    have hne : ¬ I ≤ IsLocalRing.maximalIdeal R ^ e := by
      rw [he, Ideal.zero_eq_bot]
      exact fun h ↦ hI (le_antisymm h bot_le)
    clear hI he
    induction e with
    | zero => exact (hne h0).elim
    | succ m ih =>
      by_cases hm : I ≤ IsLocalRing.maximalIdeal R ^ m
      · exact ⟨m, Nat.le_succ m, hm, hne⟩
      · obtain ⟨k, hkm, hk1, hk2⟩ := ih hm
        exact ⟨k, hkm.trans (Nat.le_succ m), hk1, hk2⟩
  obtain ⟨k, _, hk_le, hk_not⟩ := hle_ex
  obtain ⟨x, hx⟩ := IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal R)
  have hpow : ∀ n : ℕ, IsLocalRing.maximalIdeal R ^ n = Ideal.span ({x ^ n} : Set R) := fun n ↦ by
    rw [hx, Ideal.span_singleton_pow]
  have hnot_sub : ∃ y ∈ I, y ∉ IsLocalRing.maximalIdeal R ^ (k + 1) := by
    by_contra hall; push Not at hall; exact hk_not hall
  obtain ⟨y, hyI, hynot⟩ := hnot_sub
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (by rw [← hpow k]; exact hk_le hyI)
  have hu_not_m : u ∉ IsLocalRing.maximalIdeal R := by
    intro hum
    apply hynot
    rw [hpow (k + 1), Ideal.mem_span_singleton]
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hx ▸ hum)
    exact ⟨v, by calc y = x ^ k * u := hu
      _ = x ^ k * (x * v) := by rw [hv]
      _ = x ^ (k + 1) * v := by ring⟩
  have hu_unit : IsUnit u := (IsLocalRing.notMem_maximalIdeal).mp hu_not_m
  refine ⟨k, le_antisymm hk_le ?_⟩
  rw [hpow k, Ideal.span_singleton_le_iff_mem]
  have hxk : x ^ k = (↑hu_unit.unit⁻¹ : R) * y := by
    calc x ^ k = (↑hu_unit.unit⁻¹ : R) * (↑hu_unit.unit * x ^ k) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑hu_unit.unit⁻¹ : R) * (x ^ k * u) := by rw [IsUnit.unit_spec]; ring
      _ = (↑hu_unit.unit⁻¹ : R) * y := by rw [← hu]
  rw [hxk]
  exact I.mul_mem_left _ hyI

/-- Every Artinian local principal ideal ring has only finitely many ideals. -/
theorem finite_ideal_of_isArtinianRing_local_pir {R : Type*} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] [IsPrincipalIdealRing R] :
    Finite (Ideal R) := by
  have : IsNoetherianRing R := inferInstance
  obtain ⟨e, he⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).mp inferInstance
  refine Finite.of_surjective (fun k : Fin (e + 1) ↦ IsLocalRing.maximalIdeal R ^ k.1) ?_
  intro I
  by_cases hI : I = ⊥
  · exact ⟨⟨e, Nat.lt_succ_self e⟩, by dsimp only; rw [he, Ideal.zero_eq_bot, hI]⟩
  · obtain ⟨k, hk⟩ := exists_eq_maximalIdeal_pow_of_isArtinianRing_local_pir hI
    by_cases hke : k < e
    · exact ⟨⟨k, hke.trans (Nat.lt_succ_self e)⟩, hk.symm⟩
    · exfalso
      have hle : IsLocalRing.maximalIdeal R ^ k ≤ IsLocalRing.maximalIdeal R ^ e :=
        Ideal.pow_le_pow_right (Nat.le_of_not_lt hke)
      rw [he, Ideal.zero_eq_bot, ← hk] at hle
      exact hI (le_antisymm hle bot_le)

/-- In an Artinian local principal ideal ring, every ideal strictly contained in the maximal
ideal is contained in the square of the maximal ideal. -/
theorem le_maximalIdeal_sq_of_lt_maximalIdeal {R : Type*} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] [IsPrincipalIdealRing R]
    {I : Ideal R} (hI : I < IsLocalRing.maximalIdeal R) :
    I ≤ IsLocalRing.maximalIdeal R ^ 2 := by
  by_cases hbot : I = ⊥
  · rw [hbot]; exact bot_le
  · obtain ⟨k, rfl⟩ := exists_eq_maximalIdeal_pow_of_isArtinianRing_local_pir hbot
    match k with
    | 0 =>
      rw [pow_zero, Ideal.one_eq_top] at hI
      exact (not_lt_of_ge le_top hI).elim
    | 1 =>
      rw [pow_one] at hI
      exact (lt_irrefl _ hI).elim
    | n + 2 =>
      exact Ideal.pow_le_pow_right (by omega)

private lemma maximalIdeal_sq_lt_maximalIdeal_of_ne_bot {R : Type*} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R]
    (hm_ne_bot : IsLocalRing.maximalIdeal R ≠ ⊥) :
    IsLocalRing.maximalIdeal R ^ 2 < IsLocalRing.maximalIdeal R := by
  have hne : IsLocalRing.maximalIdeal R ^ 2 ≠ IsLocalRing.maximalIdeal R := by
    intro heq
    have : IsNoetherianRing R := inferInstance
    obtain ⟨e, he⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).mp inferInstance
    have hpow : ∀ n ≥ 1, IsLocalRing.maximalIdeal R ^ n = IsLocalRing.maximalIdeal R := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ k => rw [pow_succ, ih (by omega), ← sq, heq]
    cases e with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, Ideal.zero_eq_bot] at he
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (he ▸ bot_le))
    | succ d =>
      apply hm_ne_bot
      rw [← hpow (d + 1) (Nat.succ_pos d), he, Ideal.zero_eq_bot]
  exact lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) hne

/-- In an Artinian local principal ideal ring, the supremum of two ideals strictly contained
in the maximal ideal is again strictly contained in the maximal ideal. -/
theorem sup_lt_maximalIdeal_of_lt_of_lt {R : Type*} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] [IsPrincipalIdealRing R]
    {I J : Ideal R} (hI : I < IsLocalRing.maximalIdeal R)
    (hJ : J < IsLocalRing.maximalIdeal R) :
    I ⊔ J < IsLocalRing.maximalIdeal R := by
  have hm_ne_bot : IsLocalRing.maximalIdeal R ≠ ⊥ := fun hbot ↦
    not_lt_of_ge bot_le (hbot ▸ hI)
  exact lt_of_le_of_lt
    (sup_le (le_maximalIdeal_sq_of_lt_maximalIdeal hI) (le_maximalIdeal_sq_of_lt_maximalIdeal hJ))
    (maximalIdeal_sq_lt_maximalIdeal_of_ne_bot hm_ne_bot)

/-- In an Artinian local principal ideal ring with at least two non-trivial ideals,
`maximalIdeal R ^ 2` is nonzero and strictly contained in `maximalIdeal R`. -/
theorem maximalIdeal_sq_ne_bot_and_lt {R : Type*} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] [IsPrincipalIdealRing R]
    (hcard : 2 ≤ Nat.card (NonTrivialIdeal R)) :
    IsLocalRing.maximalIdeal R ^ 2 ≠ ⊥ ∧
      IsLocalRing.maximalIdeal R ^ 2 < IsLocalRing.maximalIdeal R := by
  have : Finite (Ideal R) := finite_ideal_of_isArtinianRing_local_pir
  have := Fintype.ofFinite (NonTrivialIdeal R)
  have hcard' : 2 ≤ Fintype.card (NonTrivialIdeal R) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hex : ∃ I : NonTrivialIdeal R, I.1 ≠ IsLocalRing.maximalIdeal R := by
    by_contra hall
    push Not at hall
    have hle1 : Fintype.card (NonTrivialIdeal R) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ Subtype.ext ((hall a).trans (hall b).symm)
    omega
  obtain ⟨I, hIne⟩ := hex
  have hIlt : I.1 < IsLocalRing.maximalIdeal R :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal I.2.2) hIne
  have hIle : I.1 ≤ IsLocalRing.maximalIdeal R ^ 2 := le_maximalIdeal_sq_of_lt_maximalIdeal hIlt
  have hm_ne_bot : IsLocalRing.maximalIdeal R ≠ ⊥ := fun hbot ↦
    not_lt_of_ge bot_le (hbot ▸ hIlt)
  refine ⟨fun hbot ↦ I.2.1 (le_antisymm (hIle.trans_eq hbot) bot_le),
    maximalIdeal_sq_lt_maximalIdeal_of_ne_bot hm_ne_bot⟩

/-- A local ring with exactly two non-trivial ideals is automatically a principal
ideal ring (its ideals form the chain `⊥ < K < maximalIdeal R < ⊤`). -/
theorem isPrincipalIdealRing_of_card_nonTrivialIdeal_eq_two {R : Type*} [CommRing R]
    [IsLocalRing R]
    (hcard : Nat.card (NonTrivialIdeal R) = 2) :
    IsPrincipalIdealRing R := by
  have : Finite (NonTrivialIdeal R) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (NonTrivialIdeal R)
  have hcard' : Fintype.card (NonTrivialIdeal R) = 2 := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hm_ne_top : IsLocalRing.maximalIdeal R ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hm_ne_bot : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    intro hbot
    have hcard0 : Fintype.card (NonTrivialIdeal R) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun I ↦ I.2.1 (le_antisymm ((IsLocalRing.le_maximalIdeal I.2.2).trans_eq hbot) bot_le)⟩
    omega
  let mNT : NonTrivialIdeal R := ⟨IsLocalRing.maximalIdeal R, hm_ne_bot, hm_ne_top⟩
  have hexK : ∃ K : NonTrivialIdeal R, K ≠ mNT := by
    by_contra hall
    push Not at hall
    have hle1 : Fintype.card (NonTrivialIdeal R) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
    omega
  obtain ⟨K, hKne⟩ := hexK
  have huniv : ∀ I : NonTrivialIdeal R, I = K ∨ I = mNT := by
    intro I
    by_contra hnot
    push Not at hnot
    have hsub : ({K, mNT, I} : Finset (NonTrivialIdeal R)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hnot.2.symm]
      · simp [hKne, hnot.1.symm]
    have hle := Finset.card_le_univ ({K, mNT, I} : Finset (NonTrivialIdeal R))
    omega
  refine ⟨fun I ↦ ?_⟩
  by_cases hI0 : I = ⊥
  · exact ⟨0, by simp [hI0]⟩
  · by_cases hI1 : I = ⊤
    · exact ⟨1, by simp [hI1]⟩
    · rcases huniv ⟨I, hI0, hI1⟩ with hIK | hIm
      · obtain ⟨x, hxK, hx0⟩ : ∃ x ∈ K.1, x ≠ 0 := by
          by_contra hall; push Not at hall
          exact K.2.1 (le_antisymm (fun x hx ↦ Ideal.mem_bot.mpr (hall x hx)) bot_le)
        have hspan_le : Ideal.span ({x} : Set R) ≤ K.1 :=
          (Ideal.span_singleton_le_iff_mem _).mpr hxK
        have hspan0 : Ideal.span ({x} : Set R) ≠ ⊥ := fun hbot ↦
          hx0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton x)))
        have hspan1 : Ideal.span ({x} : Set R) ≠ ⊤ := fun htop ↦
          K.2.2 (top_le_iff.mp (htop.symm.trans_le hspan_le))
        rcases huniv ⟨Ideal.span {x}, hspan0, hspan1⟩ with hspK | hspm
        · exact ⟨x, (congrArg Subtype.val hIK).trans (congrArg Subtype.val hspK).symm⟩
        · exfalso
          have hmle : IsLocalRing.maximalIdeal R ≤ K.1 := by
            have heq : Ideal.span ({x} : Set R) = IsLocalRing.maximalIdeal R :=
              congrArg Subtype.val hspm
            rw [← heq]
            exact hspan_le
          exact hKne (Subtype.ext (le_antisymm (IsLocalRing.le_maximalIdeal K.2.2) hmle))
      · have hKlt : K.1 < IsLocalRing.maximalIdeal R :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal K.2.2) (fun h ↦ hKne (Subtype.ext h))
        obtain ⟨x, hxm, hxK⟩ : ∃ x ∈ IsLocalRing.maximalIdeal R, x ∉ K.1 := by
          by_contra hall; push Not at hall; exact not_le_of_gt hKlt hall
        have hx0 : x ≠ 0 := fun h0 ↦ hxK (h0 ▸ K.1.zero_mem)
        have hspan_le : Ideal.span ({x} : Set R) ≤ IsLocalRing.maximalIdeal R :=
          (Ideal.span_singleton_le_iff_mem _).mpr hxm
        have hspan0 : Ideal.span ({x} : Set R) ≠ ⊥ := fun hbot ↦
          hx0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton x)))
        have hspan1 : Ideal.span ({x} : Set R) ≠ ⊤ := fun htop ↦
          hm_ne_top (top_le_iff.mp (by rw [← htop]; exact hspan_le))
        rcases huniv ⟨Ideal.span {x}, hspan0, hspan1⟩ with hspK | hspm
        · exfalso
          have hxK' : x ∈ K.1 :=
            (congrArg Subtype.val hspK) ▸ Ideal.subset_span (Set.mem_singleton x)
          exact hxK hxK'
        · exact ⟨x, (congrArg Subtype.val hIm).trans (congrArg Subtype.val hspm).symm⟩

end RingStructure

end

end Papers.arxiv_2303_05931
