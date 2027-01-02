# Data

- `bcn_arrays.txt`: the 1414 intersection arrays of diameter 3 and 4 from the machine-readable files IA3P, IA4A, IA4B, IA4C, IA4P of A. E. Brouwer's version of the tables of Brouwer, Cohen and Neumaier (https://www.win.tue.nl/~aeb/drg/drgtables.html), numbers only, read on 1–2 January 2027. One line per array: type, then b_0 … b_{d−1}, then c_1 … c_d.
- `results.tsv`: for each of the 445 arrays with integral eigenvalues the number of vertices, the array and the answer (1: a scheme lattice exists, 0: none exists).
- `certificates.jsonl`: for each of the 433 arrays with answer 1 the numbers D_t and the local lattices at every bad prime, as explicit bases in coordinates of orthogonal lines of the eigenspaces.
