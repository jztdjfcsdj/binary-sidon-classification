import Mathlib

/-!
# Aperiodicity of pair sums of binary Sidon sets

Revision 3 for the Lean Web editor (v4.37.0-rc2).
Not kernel-checked in the producing environment. No proof holes are intentional.
-/

open scoped BigOperators

namespace APNLean

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- Every element has order dividing two. -/
def Binary (V : Type*) [AddCommGroup V] : Prop := ∀ x : V, x + x = 0

/-- Unordered pair sums are unique. -/
def IsSidon (S : Finset V) : Prop :=
  ∀ ⦃P Q : Finset V⦄, P ∈ S.powersetCard 2 → Q ∈ S.powersetCard 2 →
    (∑ x ∈ P, x) = (∑ x ∈ Q, x) → P = Q

/-- Sums of distinct unordered pairs. -/
def pairSums (S : Finset V) : Finset V :=
  (S.powersetCard 2).image (fun P => ∑ x ∈ P, x)

private lemma cancel₂ (h : Binary V) (x y : V) : x + (x + y) = y := by
  rw [← add_assoc, h x, zero_add]

private lemma add_eq_zero_iff (h : Binary V) (x y : V) : x + y = 0 ↔ x = y := by
  constructor
  · intro e
    calc x = x + 0 := (add_zero x).symm
         _ = x + (x + y) := by rw [e]
         _ = y := cancel₂ h x y
  · rintro rfl
    exact h x

private lemma even_smul (h : Binary V) (k : ℕ) (hk : k % 2 = 0) (x : V) :
    k • x = 0 := by
  have e : k = (k / 2) * 2 := by omega
  calc
    k • x = ((k / 2) * 2) • x := congrArg (fun i : ℕ => i • x) e
    _ = 0 := by rw [mul_nsmul, two_nsmul, h ((k / 2) • x)]

private lemma odd_smul (h : Binary V) (k : ℕ) (hk : k % 2 = 1) (x : V) :
    k • x = x := by
  have e : k = (k / 2) * 2 + 1 := by omega
  calc
    k • x = ((k / 2) * 2 + 1) • x := congrArg (fun i : ℕ => i • x) e
    _ = x := by rw [add_nsmul, mul_nsmul, two_nsmul, h ((k / 2) • x), one_nsmul, zero_add]

lemma mem_pairSums {S : Finset V} {b : V} :
    b ∈ pairSums S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x + y = b := by
  constructor
  · intro hb
    obtain ⟨P, hp, he⟩ := Finset.mem_image.mp hb
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨x, hsub (by simp), y, hsub (by simp), hxy, by simpa [Finset.sum_pair hxy] using he⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨{x,y}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp [hxy]
    · exact Finset.sum_pair hxy

lemma zero_not_mem_pairSums (h : Binary V) (S : Finset V) :
    (0 : V) ∉ pairSums S := by
  intro hz
  obtain ⟨x, _, y, _, hxy, he⟩ := mem_pairSums.mp hz
  exact hxy ((add_eq_zero_iff h x y).mp he)

lemma card_pairSums {S : Finset V} (hs : IsSidon S) :
    (pairSums S).card = S.card * (S.card - 1) / 2 := by
  unfold pairSums
  rw [Finset.card_image_of_injOn (show Set.InjOn (fun P : Finset V => ∑ x ∈ P, x)
    (↑(S.powersetCard 2) : Set (Finset V)) from fun _ hp _ hq he => hs hp hq he)]
  rw [Finset.card_powersetCard, Nat.choose_two_right]

/-- There are |S|-1 two-subsets containing a fixed member. -/
private lemma card_pairs_through (S : Finset V) (x : V) (hx : x ∈ S) :
    ((S.powersetCard 2).filter (fun P => x ∈ P)).card = S.card - 1 := by
  classical
  have he : ((S.erase x).image (fun y => ({x,y} : Finset V))) =
      (S.powersetCard 2).filter (fun P => x ∈ P) := by
    ext P
    constructor
    · intro hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, by simp⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · simp [Ne.symm hyx]
    · intro hp
      obtain ⟨hp, hxp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl
      · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm,hsub (by simp)⟩, rfl⟩
      · refine Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab,hsub (by simp)⟩, ?_⟩
        ext z; simp [or_comm]
  rw [← he, Finset.card_image_of_injOn, Finset.card_erase_of_mem hx]
  intro a ha b hb e
  have hax := (Finset.mem_erase.mp (show a ∈ S.erase x from ha)).1
  change ({x,a} : Finset V) = {x,b} at e
  have ham : a ∈ ({x,b} : Finset V) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ham
  exact ham.resolve_left hax

private lemma nsmul_sum_aux (T : Finset V) (k : ℕ) :
    (∑ x ∈ T, k • x) = k • (∑ x ∈ T, x) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, nsmul_add]

/-- Each member of S occurs in exactly |S|-1 unordered pairs. -/
lemma sum_pairSums {S : Finset V} (hs : IsSidon S) :
    (∑ b ∈ pairSums S, b) = (S.card - 1) • (∑ x ∈ S, x) := by
  classical
  unfold pairSums
  rw [Finset.sum_image (show Set.InjOn (fun P : Finset V => ∑ x ∈ P, x)
    (↑(S.powersetCard 2) : Set (Finset V)) from fun _ hp _ hq he => hs hp hq he)]
  calc
    (∑ P ∈ S.powersetCard 2, ∑ x ∈ P, x) =
        ∑ P ∈ S.powersetCard 2, ∑ x ∈ S, if x ∈ P then x else 0 := by
      apply Finset.sum_congr rfl
      intro P hp
      rw [← Finset.sum_filter]
      have hsub := (Finset.mem_powersetCard.mp hp).1
      congr 1
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun hx => ⟨hsub hx,hx⟩, fun hx => hx.2⟩
    _ = ∑ x ∈ S, ∑ P ∈ S.powersetCard 2, if x ∈ P then x else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, (S.card - 1) • x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter, Finset.sum_const, card_pairs_through S x hx]
    _ = (S.card - 1) • (∑ x ∈ S, x) := nsmul_sum_aux S (S.card - 1)

/-- Summing over a disjoint family of equal-sized blocks. -/
private lemma partition_count_sum {I : Type*} [DecidableEq I]
    (J : Finset I) (P : I → Finset V) (T : Finset V) (k : ℕ) (v : V)
    (hu : J.biUnion P = T)
    (hd : (↑J : Set I).PairwiseDisjoint P)
    (hc : ∀ i ∈ J, (P i).card = k)
    (hs : ∀ i ∈ J, (∑ x ∈ P i, x) = v) :
    T.card = J.card * k ∧ (∑ x ∈ T, x) = J.card • v := by
  constructor
  · rw [← hu, Finset.card_biUnion hd]
    calc
      (∑ i ∈ J, (P i).card) = ∑ _i ∈ J, k := Finset.sum_congr rfl hc
      _ = J.card * k := by simp [Finset.sum_const, nsmul_eq_mul]
  · rw [← hu, Finset.sum_biUnion hd]
    calc
      (∑ i ∈ J, ∑ x ∈ P i, x) = ∑ _i ∈ J, v := Finset.sum_congr rfl hs
      _ = J.card • v := by simp

/-- If a set is invariant under a nonzero binary translation, its elements
partition into two-element orbits with constant sum c. -/
private lemma translation_partition (h : Binary V) (B : Finset V) (c : V)
    (hc : c ≠ 0) (ht : ∀ b ∈ B, b+c ∈ B) :
    ∃ k : ℕ, B.card = k*2 ∧ (∑ b ∈ B, b) = k • c := by
  classical
  let O := B.image (fun b => ({b,b+c} : Finset V))
  have hne (b : V) : b ≠ b+c := by
    intro e
    apply hc
    exact add_left_cancel (show b+c = b+0 by simpa using e.symm)
  have orbit_eq (b z : V) (hz : z ∈ ({b,b+c} : Finset V)) :
      ({b,b+c} : Finset V) = {z,z+c} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · have e : b+c+c = b := by rw [add_assoc, h c, add_zero]
      rw [e]
      ext a; simp [or_comm]
  have hu : O.biUnion id = B := by
    ext z
    constructor
    · intro hz
      obtain ⟨P,hP,hzP⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hP
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hzP
      rcases hzP with rfl | rfl
      · exact hb
      · exact ht b hb
    · intro hz
      exact Finset.mem_biUnion.mpr ⟨{z,z+c}, Finset.mem_image.mpr ⟨z,hz,rfl⟩, by simp⟩
  have hd : (↑O : Set (Finset V)).PairwiseDisjoint id := by
    intro P hP R hR hPR
    apply Finset.disjoint_left.mpr
    intro z hzP hzR
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (show P ∈ O from hP)
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show R ∈ O from hR)
    exact hPR ((orbit_eq b z hzP).trans (orbit_eq a z hzR).symm)
  have hcard : ∀ P ∈ O, (id P).card = 2 := by
    intro P hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
    simp [hne b]
  have hsum : ∀ P ∈ O, (∑ x ∈ id P,x) = c := by
    intro P hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
    simp only [id_eq, Finset.sum_pair (hne b), cancel₂ h]
  exact ⟨O.card, partition_count_sum O id B 2 c hu hd hcard hsum⟩

/-- Translation invariance also partitions S minus a chosen member s into
triples of common sum s+c. -/
private lemma triple_partition (h : Binary V) {S : Finset V} (hs : IsSidon S)
    (s : V) (hsS : s ∈ S) (c : V) (hc : c ≠ 0)
    (ht : ∀ b ∈ pairSums S, b+c ∈ pairSums S) :
    ∃ k : ℕ, (S.erase s).card = k*3 ∧
      (∑ x ∈ S.erase s, x) = k • (s+c) := by
  classical
  have hcB : c ∉ pairSums S := by
    intro hm
    have hz := ht c hm
    rw [h c] at hz
    exact zero_not_mem_pairSums h S hz
  let T := S.erase s
  let J := (T.powersetCard 3).filter (fun P => (∑ x ∈ P, x) = s+c)
  have hu : J.biUnion id = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨P,hP,hxP⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).1 hxP
    · intro hx
      obtain ⟨hxs,hxS⟩ := Finset.mem_erase.mp (show x ∈ S.erase s from hx)
      have hB : s+x ∈ pairSums S := mem_pairSums.mpr ⟨s,hsS,x,hxS,hxs.symm,rfl⟩
      obtain ⟨y,hy,z,hz,hyz,he⟩ := mem_pairSums.mp (ht (s+x) hB)
      have hys : y ≠ s := by
        intro e; subst y
        have hh : s+z = s+(x+c) := he.trans (by abel)
        have hz' : z = x+c := add_left_cancel hh
        have e' : x+z = c := by rw [hz',cancel₂ h]
        by_cases hxz : x = z
        · exact hc (e'.symm.trans (by rw [← hxz, h x]))
        · exact hcB (mem_pairSums.mpr ⟨x,hxS,z,hz,hxz,e'⟩)
      have hzs : z ≠ s := by
        intro e; subst z
        have hh : s+y = s+(x+c) := (by calc
          s+y = y+s := add_comm _ _
          _ = s+x+c := he
          _ = s+(x+c) := by abel)
        have hy' : y = x+c := add_left_cancel hh
        have e' : x+y = c := by rw [hy',cancel₂ h]
        by_cases hxy : x = y
        · exact hc (e'.symm.trans (by rw [← hxy, h x]))
        · exact hcB (mem_pairSums.mpr ⟨x,hxS,y,hy,hxy,e'⟩)
      have hyx : y ≠ x := by
        intro e; subst y
        have hh : x+z = x+(s+c) := he.trans (by abel)
        have hz' : z = s+c := add_left_cancel hh
        have e' : s+z = c := by rw [hz',cancel₂ h]
        exact hcB (mem_pairSums.mpr ⟨s,hsS,z,hz,hzs.symm,e'⟩)
      have hzx : z ≠ x := by
        intro e; subst z
        have hh : x+y = x+(s+c) := (by calc
          x+y = y+x := add_comm _ _
          _ = s+x+c := he
          _ = x+(s+c) := by abel)
        have hy' : y = s+c := add_left_cancel hh
        have e' : s+y = c := by rw [hy',cancel₂ h]
        exact hcB (mem_pairSums.mpr ⟨s,hsS,y,hy,hys.symm,e'⟩)
      refine Finset.mem_biUnion.mpr ⟨{x,y,z}, ?_, by simp⟩
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        constructor
        · intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact hx
          · exact Finset.mem_erase.mpr ⟨hys,hy⟩
          · exact Finset.mem_erase.mpr ⟨hzs,hz⟩
        · exact Finset.card_eq_three.mpr ⟨x,y,z,hyx.symm,hzx.symm,hyz,rfl⟩
      · rw [Finset.sum_insert (by simp [hyx.symm,hzx.symm]), Finset.sum_pair hyz, he]
        rw [show s+x+c = x+(s+c) by abel, cancel₂ h]
  have hd : (↑J : Set (Finset V)).PairwiseDisjoint id := by
    intro P hp R hr hPR
    apply Finset.disjoint_left.mpr
    intro x hxP hxR
    change x ∈ P at hxP
    change x ∈ R at hxR
    have hP := Finset.mem_filter.mp (show P ∈ J from hp)
    have hR := Finset.mem_filter.mp (show R ∈ J from hr)
    have hp' := Finset.mem_powersetCard.mp hP.1
    have hr' := Finset.mem_powersetCard.mp hR.1
    let P' := P.erase x
    let R' := R.erase x
    have hp2 : P'.card = 2 := by
      have hcard : P.card = 3 := hp'.2
      calc
        (P.erase x).card = P.card - 1 :=
          Finset.card_erase_of_mem (s := P) (a := x) hxP
        _ = 2 := by rw [hcard]
    have hr2 : R'.card = 2 := by
      have hcard : R.card = 3 := hr'.2
      calc
        (R.erase x).card = R.card - 1 :=
          Finset.card_erase_of_mem (s := R) (a := x) hxR
        _ = 2 := by rw [hcard]
    have hpS : P' ∈ S.powersetCard 2 := by
      refine Finset.mem_powersetCard.mpr ⟨?_,hp2⟩
      intro y hy
      exact (Finset.mem_erase.mp (hp'.1 (Finset.mem_of_mem_erase hy))).2
    have hrS : R' ∈ S.powersetCard 2 := by
      refine Finset.mem_powersetCard.mpr ⟨?_,hr2⟩
      intro y hy
      exact (Finset.mem_erase.mp (hr'.1 (Finset.mem_of_mem_erase hy))).2
    have eP : x + (∑ y ∈ P', y) = ∑ y ∈ P,y := by
      exact Finset.add_sum_erase P (fun y : V => y) hxP
    have eR : x + (∑ y ∈ R', y) = ∑ y ∈ R,y := by
      exact Finset.add_sum_erase R (fun y : V => y) hxR
    have es : (∑ y ∈ P',y) = ∑ y ∈ R',y := by
      apply add_left_cancel (a := x)
      rw [eP,eR,hP.2,hR.2]
    have ee := hs hpS hrS es
    apply hPR
    calc P = insert x P' := (Finset.insert_erase hxP).symm
         _ = insert x R' := congrArg (insert x) ee
         _ = R := Finset.insert_erase hxR
  have hcard : ∀ P ∈ J, (id P).card = 3 := fun P hp =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  have hsum : ∀ P ∈ J, (∑ x ∈ id P,x) = s+c := fun P hp => (Finset.mem_filter.mp hp).2
  exact ⟨J.card, partition_count_sum J id T 3 (s+c) hu hd hcard hsum⟩

/-- Main theorem: a binary Sidon set of positive size divisible by 8
has an aperiodic set of unordered pair sums. -/
theorem sidon_pairSums_no_period (h : Binary V) {S : Finset V}
    (hs : IsSidon S) (hpos : 0 < S.card) (h8 : S.card % 8 = 0)
    (c : V) (hc : c ≠ 0) : ¬ ∀ b ∈ pairSums S, b+c ∈ pairSums S := by
  classical
  intro ht
  obtain ⟨k,hk,hks⟩ := translation_partition h (pairSums S) c hc ht
  have hB4 : (pairSums S).card % 4 = 0 := by
    rw [card_pairSums hs]
    have e : S.card = 8*(S.card/8) := by omega
    have e' : S.card * (S.card-1) = 8*((S.card/8)*(S.card-1)) := by
      calc S.card * (S.card-1) = (8*(S.card/8))*(S.card-1) :=
             congrArg (fun k : ℕ => k*(S.card-1)) e
           _ = _ := by ring
    rw [e']
    omega
  have hk2 : k % 2 = 0 := by omega
  have hBsum : (∑ b ∈ pairSums S,b) = 0 := hks.trans (even_smul h k hk2 c)
  have hSsum : (∑ x ∈ S,x) = 0 := by
    rw [sum_pairSums hs, odd_smul h (S.card-1) (by omega)] at hBsum
    exact hBsum
  obtain ⟨s,hsS⟩ := Finset.card_pos.mp hpos
  obtain ⟨l,hl,hls⟩ := triple_partition h hs s hsS c hc ht
  have hcard : (S.erase s).card + 1 = S.card := Finset.card_erase_add_one hsS
  have hl2 : l % 2 = 1 := by omega
  have hTsum : (∑ x ∈ S.erase s,x) = s+c := hls.trans (odd_smul h l hl2 (s+c))
  have ee : (∑ x ∈ S,x) = c := by
    calc (∑ x ∈ S,x) = s + (∑ x ∈ S.erase s,x) := by
           exact (Finset.add_sum_erase S (fun x : V => x) hsS).symm
         _ = c := by rw [hTsum,cancel₂ h]
  exact hc (ee.symm.trans hSsum)

end APNLean

#print axioms APNLean.sidon_pairSums_no_period
/-!
The following extension targets the same Lean Web environment as the checked
core: Lean v4.37.0-rc2 with its Mathlib snapshot. It has not been compiled in
this environment. No additional assumptions on the Sidon set are introduced.
-/

namespace APNLean

open scoped BigOperators

section Elementary
variable {V : Type*} [AddCommGroup V] [DecidableEq V]

private lemma sidon_mono_aux {S T : Finset V} (hST : S ⊆ T)
    (hT : IsSidon T) : IsSidon S := by
  intro P Q hp hq he
  apply hT _ _ he
  · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
    exact Finset.mem_powersetCard.mpr ⟨fun _ hx => hST (hsub hx), hcard⟩
  · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hq
    exact Finset.mem_powersetCard.mpr ⟨fun _ hx => hST (hsub hx), hcard⟩

private lemma pair_mem_aux {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ({x,y} : Finset V) ∈ S.powersetCard 2 := by
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · simp [hxy]

private lemma pairSums_insert_aux (S : Finset V) (x : V) (hx : x ∉ S) :
    pairSums (insert x S) = pairSums S ∪ S.image (fun y => x+y) := by
  ext b
  constructor
  · intro hb
    obtain ⟨y,hy,z,hz,hyz,he⟩ := mem_pairSums.mp hb
    apply Finset.mem_union.mpr
    rcases Finset.mem_insert.mp hy with hye | hyS
    · subst y
      right
      refine Finset.mem_image.mpr ⟨z, ?_, he⟩
      exact (Finset.mem_insert.mp hz).resolve_left hyz.symm
    · rcases Finset.mem_insert.mp hz with hze | hzS
      · subst z
        right
        exact Finset.mem_image.mpr ⟨y,hyS,(add_comm x y).trans he⟩
      · left
        exact mem_pairSums.mpr ⟨y,hyS,z,hzS,hyz,he⟩
  · intro hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨y,hy,z,hz,hyz,he⟩ := mem_pairSums.mp hb
      exact mem_pairSums.mpr ⟨y,Finset.mem_insert_of_mem hy,
        z,Finset.mem_insert_of_mem hz,hyz,he⟩
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hb
      exact mem_pairSums.mpr ⟨x,by simp,y,Finset.mem_insert_of_mem hy,
        fun e => hx (e.symm ▸ hy),he⟩

private lemma pairSums_insert_disjoint_aux (S : Finset V) (x : V)
    (hx : x ∉ S) (hs : IsSidon (insert x S)) :
    Disjoint (pairSums S) (S.image (fun y => x+y)) := by
  apply Finset.disjoint_left.mpr
  intro b hb1 hb2
  obtain ⟨y,hy,z,hz,hyz,he⟩ := mem_pairSums.mp hb1
  obtain ⟨w,hw,he'⟩ := Finset.mem_image.mp hb2
  have hxw : x ≠ w := fun e => hx (e.symm ▸ hw)
  have hp := pair_mem_aux (S := insert x S) (x := x) (y := w)
    (by simp) (Finset.mem_insert_of_mem hw) hxw
  have hq := pair_mem_aux (S := insert x S) (Finset.mem_insert_of_mem hy)
    (Finset.mem_insert_of_mem hz) hyz
  have hsum : (∑ a ∈ ({x,w} : Finset V),a) = ∑ a ∈ ({y,z} : Finset V),a := by
    rw [Finset.sum_pair hxw, Finset.sum_pair hyz, he, he']
  have ee := hs hp hq hsum
  have hm : x ∈ ({y,z} : Finset V) := by rw [← ee]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with e | e
  · exact hx (e.symm ▸ hy)
  · exact hx (e.symm ▸ hz)

/-- Square identity for an integer-valued character on a binary Sidon set. -/
private lemma character_square_aux (f : V → ℤ)
    (hf : ∀ x y, f (x+y) = f x * f y) (hunit : ∀ x, f x ^ 2 = 1)
    (S : Finset V) (hs : IsSidon S) :
    (∑ x ∈ S, f x)^2 = (S.card : ℤ) + 2 * ∑ b ∈ pairSums S, f b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hB : pairSums (∅ : Finset V) = ∅ := by
      ext b
      constructor
      · intro hb
        obtain ⟨y, hy, z, hz, hyz, he⟩ := mem_pairSums.mp hb
        exact False.elim (by simpa using hy)
      · simp
    simp [hB]
  | @insert x S hx ih =>
    have hsub : S ⊆ insert x S := fun _ hy => Finset.mem_insert_of_mem hy
    have hi := ih (sidon_mono_aux hsub hs)
    have hd := pairSums_insert_disjoint_aux S x hx hs
    have hinj : Set.InjOn (fun y : V => x+y) (↑S : Set V) := by
      intro a _ b _ he
      exact add_left_cancel he
    have hsum : (∑ b ∈ S.image (fun y => x+y), f b) =
        f x * ∑ y ∈ S, f y := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => hf x y)
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx,
      pairSums_insert_aux S x hx, Finset.sum_union hd, hsum]
    push_cast
    nlinarith [hi, hunit x]

private lemma image_add_of_period_aux (h : Binary V) (B : Finset V) (c : V)
    (ht : ∀ b ∈ B, b+c ∈ B) : B.image (fun b => b+c) = B := by
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact ht a ha
  · intro hb
    exact Finset.mem_image.mpr ⟨b+c,ht b hb,by rw [add_assoc,h c,add_zero]⟩

private lemma period_sum_zero_aux (h : Binary V) (B : Finset V) (c : V)
    (ht : ∀ b ∈ B, b+c ∈ B) (f : V → ℤ)
    (hf : ∀ x y, f (x+y) = f x * f y) (hc : f c = -1) :
    ∑ b ∈ B, f b = 0 := by
  classical
  have hinj : Set.InjOn (fun b : V => b+c) (↑B : Set V) := by
    intro a _ b _ he
    exact add_right_cancel he
  have he : (∑ b ∈ B, f (b+c)) = ∑ b ∈ B, f b := by
    calc
      _ = ∑ b ∈ B.image (fun b => b+c), f b := (Finset.sum_image hinj).symm
      _ = _ := by rw [image_add_of_period_aux h B c ht]
  have hh : (∑ b ∈ B, f (b+c)) = -(∑ b ∈ B, f b) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [hf, hc]
    ring
  rw [hh] at he
  omega

/-- A four-element Sidon set has the stated period. -/
lemma card_four_period (h : Binary V) {S : Finset V} (h4 : S.card = 4) :
    ∀ b ∈ pairSums S, b + (∑ x ∈ S, x) ∈ pairSums S := by
  classical
  intro b hb
  obtain ⟨P,hP,hbP⟩ := Finset.mem_image.mp hb
  change (∑ x ∈ P, x) = b at hbP
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hP
  let T := S \ P
  have hT : T ∈ S.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      exact (Finset.mem_sdiff.mp hx).1
    · change (S \ P).card = 2
      rw [Finset.card_sdiff_of_subset hsub,h4,hcard]
  have he : (∑ x ∈ T,x) + (∑ x ∈ P,x) = ∑ x ∈ S,x :=
    Finset.sum_sdiff hsub
  apply Finset.mem_image.mpr
  refine ⟨T,hT,?_⟩
  rw [← he,hbP,add_comm (∑ x ∈ T,x) b,cancel₂ h]

lemma card_four_sum_ne_zero (h : Binary V) {S : Finset V}
    (hs : IsSidon S) (h4 : S.card = 4) : (∑ x ∈ S,x) ≠ 0 := by
  classical
  intro hz
  have hpos : 0 < (S.powersetCard 2).card := by
    rw [Finset.card_powersetCard,h4] <;> decide
  obtain ⟨P,hP⟩ := Finset.card_pos.mp hpos
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hP
  let T := S \ P
  have hT : T ∈ S.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      exact (Finset.mem_sdiff.mp hx).1
    · change (S \ P).card = 2
      rw [Finset.card_sdiff_of_subset hsub,h4,hcard]
  have he : (∑ x ∈ T,x) + (∑ x ∈ P,x) = 0 := by
    exact (Finset.sum_sdiff hsub).trans hz
  have ee := hs hT hP ((add_eq_zero_iff h _ _).mp he)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have haT : a ∈ T := ee.symm ▸ ha
  exact (Finset.mem_sdiff.mp haT).2 ha

end Elementary

section Fourier

/-- Explicit binary vector space. -/
abbrev BinVec (N : ℕ) := Fin N → ZMod 2

private lemma binVec_binary (N : ℕ) : Binary (BinVec N) := by
  intro x
  funext i
  change x i + x i = 0
  have h : ∀ z : ZMod 2, z+z=0 := by decide
  exact h (x i)

private def sign2 (z : ZMod 2) : ℤ := if z=0 then 1 else -1

private lemma sign2_add (x y : ZMod 2) : sign2 (x+y) = sign2 x * sign2 y := by
  have h : ∀ a b : ZMod 2, sign2 (a+b) = sign2 a * sign2 b := by decide
  exact h x y

private def bdot {N : ℕ} (a x : BinVec N) : ZMod 2 := ∑ i, a i * x i
private def bchi {N : ℕ} (a x : BinVec N) : ℤ := sign2 (bdot a x)

private lemma bchi_symm {N : ℕ} (a x : BinVec N) : bchi a x = bchi x a := by
  unfold bchi bdot
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private lemma bchi_add {N : ℕ} (a x y : BinVec N) :
    bchi a (x+y) = bchi a x * bchi a y := by
  have hd : bdot a (x+y) = bdot a x + bdot a y := by
    simp only [bdot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  unfold bchi
  rw [hd,sign2_add]

private lemma bchi_add_left {N : ℕ} (a b x : BinVec N) :
    bchi (a+b) x = bchi a x * bchi b x := by
  calc
    _ = bchi x (a+b) := bchi_symm _ _
    _ = bchi x a * bchi x b := bchi_add _ _ _
    _ = _ := by rw [bchi_symm x a,bchi_symm x b]

private lemma bchi_cases {N : ℕ} (a x : BinVec N) :
    bchi a x = 1 ∨ bchi a x = -1 := by
  unfold bchi sign2
  split <;> simp

private lemma bchi_sq {N : ℕ} (a x : BinVec N) : bchi a x ^ 2 = 1 := by
  rcases bchi_cases a x with h | h <;> rw [h] <;> norm_num

private lemma bchi_sep {N : ℕ} {x : BinVec N} (hx : x ≠ 0) :
    ∃ a : BinVec N, bchi a x = -1 := by
  classical
  have he : ∃ i, x i ≠ 0 := by
    by_contra! hn
    apply hx
    funext i
    exact hn i
  obtain ⟨i,hi⟩ := he
  let a : BinVec N := fun j => if j=i then 1 else 0
  have hi1 : x i = 1 := by
    have h : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact h (x i) hi
  have hd : bdot a x = x i := by
    unfold bdot
    calc
      (∑ j : Fin N, a j * x j) = a i * x i := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          simp [a,hj]
        · simp
      _ = x i := by simp [a]
  refine ⟨a,?_⟩
  simp [bchi,hd,hi1,sign2]

/-- Character orthogonality, proved by a sign-reversing translation. -/
private lemma bchi_orthog {N : ℕ} (x : BinVec N) :
    (∑ a : BinVec N, bchi a x) = if x=0 then (2:ℤ)^N else 0 := by
  classical
  by_cases hx : x=0
  · subst x
    simp [bchi,bdot,sign2,Fintype.card_fun,ZMod.card]
  · rw [if_neg hx]
    obtain ⟨b,hb⟩ := bchi_sep hx
    have he : (∑ a : BinVec N, bchi (a+b) x) = ∑ a : BinVec N, bchi a x := by
      exact Equiv.sum_comp (Equiv.addRight b) (fun a : BinVec N => bchi a x)
    have hh : (∑ a : BinVec N, bchi (a+b) x) = -(∑ a : BinVec N, bchi a x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [bchi_add_left,hb]
      ring
    rw [hh] at he
    omega

private def bWalsh {N : ℕ} (S : Finset (BinVec N)) (a : BinVec N) : ℤ :=
  ∑ x ∈ S, bchi a x

private lemma bWalsh_inversion {N : ℕ} (S : Finset (BinVec N)) (s : BinVec N) :
    (∑ a : BinVec N, bWalsh S a * bchi a s) =
      if s ∈ S then (2:ℤ)^N else 0 := by
  classical
  calc
    _ = ∑ a : BinVec N, ∑ x ∈ S, bchi a (x+s) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold bWalsh
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun x _ => (bchi_add a x s).symm)
    _ = ∑ x ∈ S, ∑ a : BinVec N, bchi a (x+s) := Finset.sum_comm
    _ = _ := by
      simp [bchi_orthog,add_eq_zero_iff (binVec_binary N)]

/-- A nonzero period forces the size to be a square of a power of two. -/
lemma sidon_period_card_power_four {N : ℕ} {S : Finset (BinVec N)}
    (hs : IsSidon S) (hpos : 0 < S.card) {c : BinVec N} (hc : c ≠ 0)
    (ht : ∀ b ∈ pairSums S, b+c ∈ pairSums S) :
    ∃ j : ℕ, S.card = (2^j)^2 := by
  classical
  have h := binVec_binary N
  have hcB : c ∉ pairSums S := by
    intro hm
    have hz := ht c hm
    rw [h c] at hz
    exact zero_not_mem_pairSums h S hz
  have hW (a : BinVec N) (ha : bchi a c = -1) :
      bWalsh S a ^ 2 = (S.card : ℤ) := by
    unfold bWalsh
    have he := character_square_aux (bchi a) (bchi_add a) (bchi_sq a) S hs
    have hz := period_sum_zero_aux h (pairSums S) c ht (bchi a) (bchi_add a) ha
    rw [hz,mul_zero,add_zero] at he
    exact he
  obtain ⟨a0,ha0⟩ := bchi_sep hc
  let r : ℕ := (bWalsh S a0).natAbs
  have hr : r*r = S.card := by
    have he := congrArg Int.natAbs (hW a0 ha0)
    simpa [r,pow_two,Int.natAbs_mul] using he
  have hrZ : (r:ℤ)^2 = (S.card:ℤ) := by
    exact_mod_cast (show r^2 = S.card by simpa [pow_two] using hr)
  obtain ⟨s,hsS⟩ := Finset.card_pos.mp hpos
  have hsc : s+c ∉ S := by
    intro hm
    apply hcB
    have hne : s ≠ s+c := by
      intro he
      apply hc
      exact add_left_cancel (show s+c = s+0 by simpa using he.symm)
    exact mem_pairSums.mpr ⟨s,hsS,s+c,hm,hne,cancel₂ h s c⟩
  have hdiv (a : BinVec N) : (r:ℤ) ∣
      bWalsh S a * (bchi a s - bchi a (s+c)) := by
    rcases bchi_cases a c with ha | ha
    · rw [bchi_add,ha,mul_one,sub_self,mul_zero]
      exact dvd_zero _
    · have hsq : bWalsh S a ^ 2 = (r:ℤ)^2 := (hW a ha).trans hrZ.symm
      have hfac : (bWalsh S a - (r:ℤ)) * (bWalsh S a + (r:ℤ)) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with he | he
      · have hw : bWalsh S a = (r:ℤ) := by linarith
        rw [hw]
        exact ⟨_,rfl⟩
      · have hw : bWalsh S a = -(r:ℤ) := by linarith
        rw [hw]
        refine ⟨-(bchi a s - bchi a (s+c)),?_⟩
        ring
  have hd : (r:ℤ) ∣ (∑ a : BinVec N,
      bWalsh S a * (bchi a s - bchi a (s+c))) :=
    Finset.dvd_sum (fun a _ => hdiv a)
  have hsum : (∑ a : BinVec N, bWalsh S a * (bchi a s - bchi a (s+c))) =
      (2:ℤ)^N := by
    simp only [mul_sub,Finset.sum_sub_distrib,bWalsh_inversion,if_pos hsS,if_neg hsc,sub_zero]
  rw [hsum] at hd
  obtain ⟨k,hk⟩ := hd
  have hk' : ((2^N : ℕ):ℤ) = (r:ℤ)*k := by
    push_cast
    exact hk
  have hnat : 2^N = r*k.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hk'
  have hdN : r ∣ 2^N := ⟨k.natAbs,hnat⟩
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdN
  refine ⟨j,?_⟩
  calc
    S.card = r*r := hr.symm
    _ = (2^j)^2 := by rw [hj,pow_two]

/-- Complete classification for finite binary vector spaces. -/
theorem sidon_pairSums_period_classification {N : ℕ} {S : Finset (BinVec N)}
    (hs : IsSidon S) (hsize : 2 ≤ S.card) (c : BinVec N) :
    (∀ b ∈ pairSums S, b+c ∈ pairSums S) ↔
      c=0 ∨ (S.card=4 ∧ c=∑ x ∈ S,x) := by
  classical
  have h := binVec_binary N
  constructor
  · intro ht
    by_cases hc : c=0
    · exact Or.inl hc
    · right
      obtain ⟨j,hj⟩ := sidon_period_card_power_four hs (by omega) hc ht
      have h4 : S.card=4 := by
        rcases j with _ | j
        · norm_num at hj
          omega
        · rcases j with _ | j
          · norm_num at hj ⊢ <;> assumption
          · have he : (2:ℕ)^(j+1+1) = 4*2^j := by
              rw [pow_succ,pow_succ]
              ring
            have h8 : S.card % 8 = 0 := by
              have he' : S.card = 8*(2*(2^j)^2) := by
                rw [hj,he]
                ring
              omega
            exact False.elim (sidon_pairSums_no_period h hs (by omega) h8 c hc ht)
      refine ⟨h4,?_⟩
      obtain ⟨s,hsS⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      obtain ⟨l,hl,hls⟩ := triple_partition h hs s hsS c hc ht
      have hcard := Finset.card_erase_add_one hsS
      have hl1 : l=1 := by omega
      rw [hl1,one_nsmul] at hls
      symm
      calc
        (∑ x ∈ S,x) = s+(∑ x ∈ S.erase s,x) :=
          (Finset.add_sum_erase S (fun x : BinVec N => x) hsS).symm
        _ = c := by rw [hls,cancel₂ h]
  · rintro (rfl | ⟨h4,rfl⟩)
    · intro b hb
      simpa using hb
    · exact card_four_period h h4

/-- In the exceptional case the second period is genuinely nonzero. -/
theorem sidon_four_exception {N : ℕ} {S : Finset (BinVec N)}
    (hs : IsSidon S) (h4 : S.card=4) :
    (∑ x ∈ S,x) ≠ 0 ∧
    (∀ b ∈ pairSums S, b+(∑ x ∈ S,x) ∈ pairSums S) :=
  ⟨card_four_sum_ne_zero (binVec_binary N) hs h4,card_four_period (binVec_binary N) h4⟩

end Fourier
end APNLean

#print axioms APNLean.sidon_period_card_power_four
#print axioms APNLean.sidon_pairSums_period_classification
#print axioms APNLean.sidon_four_exception
