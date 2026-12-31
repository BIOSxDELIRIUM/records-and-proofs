namespace MetricDim6644180

/-- W_5 (pentagonal pyramid, n=6, m=10, triangular outer face [0,1,2]): dim(G)=2, dim(G')=3 -/
def w5AdjList : List (List Bool) := [[false, true, true, true, true, true], [true, false, true, false, false, true], [true, true, false, true, false, false], [true, false, true, false, true, false], [true, false, false, true, false, true], [true, true, false, false, true, false]]
def w5Graph : Graph 6 where
  adj u v := (w5AdjList.getD u.val []).getD v.val false
  symm := by decide
  irrefl := by decide
def w5RotList : List (List (Fin 6)) := [[1, 2, 3, 4, 5], [0, 5, 2], [0, 1, 3], [0, 2, 4], [0, 3, 5], [0, 4, 1]]
def w5Rot (u : Fin 6) : List (Fin 6) := w5RotList.getD u.val []
def w5Faces : List (List (Fin 6)) := [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 1], [1, 5, 4, 3, 2]]
def w5Outer : List (Fin 6) := [0, 1, 2]
def w5DistList : List (List Nat) := [[0, 1, 1, 1, 1, 1], [1, 0, 1, 2, 2, 1], [1, 1, 0, 1, 2, 2], [1, 2, 1, 0, 1, 2], [1, 2, 2, 1, 0, 1], [1, 1, 2, 2, 1, 0]]
def w5Dist (u v : Fin 6) : Nat := (w5DistList.getD u.val []).getD v.val 0
def w5Roots : List (List (Fin 6)) := [[0, 2, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def w5Depths : List (List (List Nat)) := [[[0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 2, 3], [0, 0, 0, 3, 2, 1], [0, 0, 1, 0, 2, 1], [0, 0, 1, 2, 0, 1], [0, 0, 1, 2, 3, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 1, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 1, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]]
def w5RootOf (b1 b2 : Fin 6) : Fin 6 := (w5Roots.getD b1.val []).getD b2.val ⟨0, by omega⟩
def w5DepthOf (b1 b2 u : Fin 6) : Nat := ((w5Depths.getD b1.val []).getD b2.val []).getD u.val 0
theorem w5_three_conn : IsThreeConnected w5Graph :=
  isThreeConnected_of_via (rootOf := w5RootOf) (depthOf := w5DepthOf) (by decide)
theorem w5_planar : isValidPlanarEmbedding w5Graph w5Rot w5Faces = true := by decide
theorem w5_outer_mem : w5Outer ∈ w5Faces := by decide
theorem w5_outer_nodup : w5Outer.Nodup := by decide
theorem w5_dist_exact : IsDist w5Graph w5Dist :=
  isDist_of_cert (distCert_of_check (by decide))
theorem w5_dim_G : HasDim w5Dist 2 := by
  constructor
  · exact ⟨[3, 4], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 1) (by omega) (no_resolve1_of_check (by decide)) W (by omega)
theorem w5_dim_Gp : HasDim (pendDist w5Dist w5Outer) 3 := by
  constructor
  · exact ⟨[0, 1, 3], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 2) (by omega) (no_resolve2_pend_of_check w5_outer_nodup w5_dist_exact (by decide)) W (by omega)
theorem w5_dist_Gp_exact : IsDist (attachPendants w5Graph w5Outer) (pendDist w5Dist w5Outer) :=
  pendDist_isDist w5_outer_nodup w5_dist_exact

/-- U_8 (n=8, m=13, UNIQUE longest outer face [0,3,1,4,5,6] of length 6): dim(G)=2, dim(G')=3 -/
def u8AdjList : List (List Bool) := [[false, false, false, true, false, false, true, true], [false, false, true, true, true, false, false, false], [false, true, false, true, true, true, false, true], [true, true, true, false, false, false, false, false], [false, true, true, false, false, true, false, false], [false, false, true, false, true, false, true, false], [true, false, false, false, false, true, false, true], [true, false, true, false, false, false, true, false]]
def u8Graph : Graph 8 where
  adj u v := (u8AdjList.getD u.val []).getD v.val false
  symm := by decide
  irrefl := by decide
def u8RotList : List (List (Fin 8)) := [[6, 7, 3], [4, 3, 2], [7, 5, 4, 1, 3], [0, 2, 1], [5, 1, 2], [6, 4, 2], [0, 5, 7], [2, 0, 6]]
def u8Rot (u : Fin 8) : List (Fin 8) := u8RotList.getD u.val []
def u8Faces : List (List (Fin 8)) := [[0, 6, 7], [0, 7, 2, 3], [0, 3, 1, 4, 5, 6], [1, 3, 2], [1, 2, 4], [2, 7, 6, 5], [2, 5, 4]]
def u8Outer : List (Fin 8) := [0, 3, 1, 4, 5, 6]
def u8DistList : List (List Nat) := [[0, 2, 2, 1, 3, 2, 1, 1], [2, 0, 1, 1, 1, 2, 3, 2], [2, 1, 0, 1, 1, 1, 2, 1], [1, 1, 1, 0, 2, 2, 2, 2], [3, 1, 1, 2, 0, 1, 2, 2], [2, 2, 1, 2, 1, 0, 1, 2], [1, 3, 2, 2, 2, 1, 0, 1], [1, 2, 1, 2, 2, 2, 1, 0]]
def u8Dist (u v : Fin 8) : Nat := (u8DistList.getD u.val []).getD v.val 0
def u8Roots : List (List (Fin 8)) := [[0, 2, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]
def u8Depths : List (List (List Nat)) := [[[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 2, 1], [0, 0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 0, 1, 2, 3, 2], [0, 0, 1, 1, 0, 2, 3, 2], [0, 0, 1, 1, 1, 0, 3, 2], [0, 0, 1, 1, 1, 2, 0, 2], [0, 0, 1, 1, 1, 2, 3, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 3, 2, 1, 1], [0, 0, 2, 0, 3, 2, 1, 1], [0, 0, 2, 1, 0, 2, 1, 1], [0, 0, 2, 1, 3, 0, 1, 1], [0, 0, 2, 1, 3, 3, 0, 1], [0, 0, 2, 1, 3, 2, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 3, 2, 1, 1], [0, 2, 0, 1, 0, 2, 1, 1], [0, 2, 0, 1, 3, 0, 1, 1], [0, 2, 0, 1, 3, 4, 0, 1], [0, 2, 0, 1, 3, 2, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 2, 0, 0, 2, 1, 1], [0, 3, 2, 0, 3, 0, 1, 1], [0, 3, 2, 0, 3, 3, 0, 1], [0, 4, 3, 0, 3, 2, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 1, 0, 0, 1, 1], [0, 2, 2, 1, 0, 3, 0, 1], [0, 2, 2, 1, 0, 2, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 1, 3, 0, 0, 1], [0, 2, 2, 1, 3, 0, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 1, 3, 3, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]]
def u8RootOf (b1 b2 : Fin 8) : Fin 8 := (u8Roots.getD b1.val []).getD b2.val ⟨0, by omega⟩
def u8DepthOf (b1 b2 u : Fin 8) : Nat := ((u8Depths.getD b1.val []).getD b2.val []).getD u.val 0
theorem u8_three_conn : IsThreeConnected u8Graph :=
  isThreeConnected_of_via (rootOf := u8RootOf) (depthOf := u8DepthOf) (by decide)
theorem u8_planar : isValidPlanarEmbedding u8Graph u8Rot u8Faces = true := by decide
theorem u8_outer_mem : u8Outer ∈ u8Faces := by decide
theorem u8_outer_nodup : u8Outer.Nodup := by decide
theorem u8_outer_unique_longest : ∀ f ∈ u8Faces, f ≠ u8Outer → f.length < u8Outer.length := by decide
theorem u8_dist_exact : IsDist u8Graph u8Dist :=
  isDist_of_cert (distCert_of_check (by decide))
theorem u8_dim_G : HasDim u8Dist 2 := by
  constructor
  · exact ⟨[0, 1], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 1) (by omega) (no_resolve1_of_check (by decide)) W (by omega)
theorem u8_dim_Gp : HasDim (pendDist u8Dist u8Outer) 3 := by
  constructor
  · exact ⟨[0, 1, 2], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 2) (by omega) (no_resolve2_pend_of_check u8_outer_nodup u8_dist_exact (by decide)) W (by omega)
theorem u8_dist_Gp_exact : IsDist (attachPendants u8Graph u8Outer) (pendDist u8Dist u8Outer) :=
  pendDist_isDist u8_outer_nodup u8_dist_exact


/-- Positive control: W_5 embedded with its pentagonal face [1,5,4,3,2] (helm H_5) has dim(G') = 2 = dim(W_5). -/
def w5Pent : List (Fin 6) := [1, 5, 4, 3, 2]
theorem w5_pent_mem : w5Pent ∈ w5Faces := by decide
theorem w5_pent_nodup : w5Pent.Nodup := by decide
theorem w5_pent_dist_exact : IsDist (attachPendants w5Graph w5Pent) (pendDist w5Dist w5Pent) :=
  pendDist_isDist w5_pent_nodup w5_dist_exact
theorem w5_pent_dim_Gp : HasDim (pendDist w5Dist w5Pent) 2 := by
  constructor
  · exact ⟨[8, 9], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 1) (by omega) (no_resolve1_of_check (by decide)) W (by omega)

end MetricDim6644180
