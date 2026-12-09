param n := read "tsp.txt" as "2n" comment "me";
param m := read "tsp.txt" as "2n" comment "ne";
set V := { 0 to n - 1 };
set E := { read "tsp.txt" as "<2n, 3n>" comment "mn" };
param lb[E] := read "tsp.txt" as "<2n, 3n> 4n" comment "mn";
param ub[E] := read "tsp.txt" as "<2n, 3n> 5n" comment "mn";

var X[V*V] binary;
var U[V \ {0}] >= 2 <= n

subto degree:
  forall <i> in V:
    (sum <i,j> in E: X[i,j]) + (sum <j,i> in E: X[j,i]) == 2;

subto mtz:
  forall <i> in V \ {0}:
    forall <j> in V \ {0, i}:
      U[i] - U[j] + 1 <= (n - 1) * (1 - if <i,j> in E then X[i, j] else X[j, i])
