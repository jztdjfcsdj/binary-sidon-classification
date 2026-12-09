import Mathlib

/-!
# Aperiodicity of pair sums of binary Sidon sets

Revision 2 for the Lean Web editor (v4.37.0-rc2).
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



open scoped BigOperators
namespace APNLean

variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]

/-- APN in characteristic two: every nonzero derivative is at most 2-to-1.
The two possible solutions in a fiber are x and x+a. -/
def APN (F : V → V) : Prop :=
  ∀ a : V, a ≠ 0 → ∀ x y : V,
    F x + F (x+a) = F y + F (y+a) → y = x ∨ y = x+a

def graph (F : V → V) : Finset (V × V) :=
  Finset.univ.image (fun x => (x,F x))

lemma card_graph (F : V → V) : (graph F).card = Fintype.card V := by
  unfold graph
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro x y he; exact congrArg Prod.fst he

lemma binary_prod (h : Binary V) : Binary (V × V) := by
  intro p
  exact Prod.ext (h p.1) (h p.2)

/-- APN implies uniqueness of unordered pair sums in the graph. -/
lemma graph_sidon (h : Binary V) {F : V → V} (hf : APN F) :
    IsSidon (graph F) := by
  classical
  intro P Q hp hq he
  obtain ⟨hpS,hp2⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨hqS,hq2⟩ := Finset.mem_powersetCard.mp hq
  obtain ⟨p,r,hpr,rfl⟩ := Finset.card_eq_two.mp hp2
  obtain ⟨q,t,hqt,rfl⟩ := Finset.card_eq_two.mp hq2
  have hpG := hpS (show p ∈ ({p,r} : Finset (V × V)) by simp)
  have hrG := hpS (show r ∈ ({p,r} : Finset (V × V)) by simp)
  have hqG := hqS (show q ∈ ({q,t} : Finset (V × V)) by simp)
  have htG := hqS (show t ∈ ({q,t} : Finset (V × V)) by simp)
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (show p ∈ Finset.univ.image (fun v => (v,F v)) from hpG)
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (show r ∈ Finset.univ.image (fun v => (v,F v)) from hrG)
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (show q ∈ Finset.univ.image (fun v => (v,F v)) from hqG)
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp (show t ∈ Finset.univ.image (fun v => (v,F v)) from htG)
  rw [Finset.sum_pair hpr, Finset.sum_pair hqt] at he
  have heX : x+y = z+w := congrArg Prod.fst he
  have heY : F x+F y = F z+F w := congrArg Prod.snd he
  let a := x+y
  have ha : a ≠ 0 := by
    intro h0
    have ex : x = y := by
      calc x = x+0 := (add_zero x).symm
           _ = x+(x+y) := by rw [show x+y=0 from h0]
           _ = y := by rw [← add_assoc, h x, zero_add]
    exact hpr (by rw [ex])
  have hxa : x+a = y := by dsimp [a]; rw [← add_assoc,h x,zero_add]
  have hza : z+a = w := by dsimp [a]; rw [heX,← add_assoc,h z,zero_add]
  have hw : F x+F (x+a) = F z+F (z+a) := by rw [hxa,hza,heY]
  rcases hf a ha x z hw with hz | hz
  · have hwy : w = y := by rw [← hza,hz,hxa]
    rw [hz,hwy]
  · have hzy : z = y := hz.trans hxa
    have hwx : w = x := by
      rw [← hza,hzy]
      dsimp [a]
      rw [show y+(x+y)=x+(y+y) by abel,h y,add_zero]
    rw [hzy,hwx]
    ext u; simp [or_comm]

/-- The differential spectrum indicator, 1 exactly at nonzero attainable
input/output differences. -/
def gamma (F : V → V) (z : V × V) : ZMod 2 :=
  if z ∈ pairSums (graph F) then 1 else 0

lemma gamma_mem_binary (h : Binary V) (F : V → V) (a b : V) :
    gamma F (a,b) = 1 ↔ ∃ x : V, a ≠ 0 ∧ F x + F (x+a) = b := by
  classical
  have hg : gamma F (a,b) = 1 ↔ (a,b) ∈ pairSums (graph F) := by
    unfold gamma
    by_cases hm : (a,b) ∈ pairSums (graph F) <;> simp [hm]
  rw [hg,mem_pairSums]
  constructor
  · rintro ⟨p,hp,q,hq,hpq,he⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (show p ∈ Finset.univ.image (fun v => (v,F v)) from hp)
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (show q ∈ Finset.univ.image (fun v => (v,F v)) from hq)
    have ha : x+y = a := congrArg Prod.fst he
    have hb : F x+F y = b := congrArg Prod.snd he
    have hxa : x+a = y := by rw [← ha,← add_assoc,h x,zero_add]
    refine ⟨x,?_,by rw [hxa,hb]⟩
    intro h0
    have e : x = y := by simpa [h0] using hxa
    exact hpq (by rw [e])
  · rintro ⟨x,ha,hb⟩
    refine ⟨(x,F x),?_,(x+a,F (x+a)),?_,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨x+a,Finset.mem_univ _,rfl⟩
    · intro e
      apply ha
      have ex : x = x+a := congrArg Prod.fst e
      exact add_left_cancel (show x+a=x+0 by simpa using ex.symm)
    · apply Prod.ext
      · change x+(x+a)=a
        rw [← add_assoc,h x,zero_add]
      · exact hb

/-- The actual APN statement: neither a constant-zero nor a constant-one
nonzero derivative of gamma can exist. V models F₂ⁿ by its group law and size. -/
theorem apn_gamma_no_linear_structure (h : Binary V) (F : V → V)
    (hf : APN F) (n : ℕ) (hn : 3 ≤ n) (hsize : Fintype.card V = 2^n)
    (c : V × V) (hc : c ≠ 0) :
    ¬ ∃ k : ZMod 2, ∀ z : V × V, gamma F (z+c) + gamma F z = k := by
  classical
  let B := pairSums (graph F)
  have hS : (graph F).card = 2^n := (card_graph F).trans hsize
  have hpos : 0 < (graph F).card := by rw [hS]; positivity
  have h8 : (graph F).card % 8 = 0 := by
    rw [hS]
    have en : n = 3+(n-3) := by omega
    calc 2^n % 8 = (2^(3+(n-3)) : ℕ) % 8 := congrArg (fun i : ℕ => (2^i : ℕ)%8) en
         _ = 0 := by rw [pow_add]; norm_num [Nat.mul_mod]
  have hb2 : Binary (V × V) := binary_prod h
  rintro ⟨k,hk⟩
  have hk' : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk' with rfl | rfl
  · apply sidon_pairSums_no_period hb2 (graph_sidon h hf) hpos h8 c hc
    intro z hz
    change z ∈ B at hz
    change z+c ∈ B
    specialize hk z
    change (if z+c ∈ B then (1 : ZMod 2) else 0) + (if z ∈ B then 1 else 0) = 0 at hk
    by_contra hm
    simp [hz,hm] at hk
  · have hflip (z : V × V) : z+c ∈ B ↔ z ∉ B := by
      have e := hk z
      change (if z+c ∈ B then (1 : ZMod 2) else 0) + (if z ∈ B then 1 else 0) = 1 at e
      by_cases hz : z ∈ B <;> by_cases hz' : z+c ∈ B
      · simp only [if_pos hz,if_pos hz'] at e
        exact False.elim ((by decide : (1 : ZMod 2)+1 ≠ 1) e)
      · simp [hz,hz']
      · simp [hz,hz']
      · simp [hz,hz'] at e
    have eB : B.image (fun z => z+c) = Finset.univ \ B := by
      ext z
      simp only [Finset.mem_image,Finset.mem_sdiff,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨w,hw,rfl⟩
        intro hm
        exact (hflip w).mp hm hw
      · intro hz
        refine ⟨z+c,(hflip z).mpr hz,?_⟩
        rw [add_assoc,hb2 c,add_zero]
    have him : (B.image (fun z => z+c)).card = B.card :=
      Finset.card_image_of_injective B (fun _ _ e => add_right_cancel e)
    have hcomp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rw [← eB,him,Finset.card_univ,Fintype.card_prod,hsize] at hcomp
    have hB : B.card = (2^n : ℕ)*((2^n : ℕ)-1)/2 := by
      dsimp [B]
      rw [card_pairSums (graph_sidon h hf),hS]
    let Q : ℕ := 2^n
    have hQ : 0 < Q := by dsimp [Q]; positivity
    change B.card+B.card = Q*Q at hcomp
    change B.card = Q*(Q-1)/2 at hB
    have hmul : Q*(Q-1)+Q = Q*Q := by
      calc Q*(Q-1)+Q = Q*(Q-1)+Q*1 := by simp
           _ = Q*((Q-1)+1) := by rw [Nat.mul_add]
           _ = Q*Q := by congr 1; omega
    omega

/-- Specialization to the usual vector space of n binary coordinates. -/
theorem apn_binary_vectors_no_linear_structure (n : ℕ) (hn : 3 ≤ n)
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (hf : APN F)
    (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (hc : c ≠ 0) :
    ¬ ∃ k : ZMod 2, ∀ z, gamma F (z+c) + gamma F z = k := by
  have ht : ∀ t : ZMod 2, t+t=0 := by
    intro t
    fin_cases t <;> decide
  have hb : Binary (Fin n → ZMod 2) := by
    intro x
    funext i
    exact ht (x i)
  have hsize : Fintype.card (Fin n → ZMod 2) = 2^n := by
    simp [Fintype.card_fun, ZMod.card]
  exact apn_gamma_no_linear_structure hb F hf n hn hsize c hc

end APNLean

#print axioms APNLean.graph_sidon
#print axioms APNLean.gamma_mem_binary
#print axioms APNLean.apn_gamma_no_linear_structure
#print axioms APNLean.apn_binary_vectors_no_linear_structure
