# SPDX-License-Identifier: Apache-2.0
"""Link mathematical statements to the declarations that establish them."""
import re

# Label | article reference | title | scope | source file and declaration pairs
DATA = """eq:model|(1)|Map, changes, and maximum|Use all words. Replacing a symbol by itself counts zero. Distinct changing pairs give distinct neighbors.|Model.Word Model.put Model.essential Model.changes Model.degreeAt Model.sensitivity Local.moving Local.degree_sum
graph|Model|Correspondence with the graph|A coordinate is essential exactly when an edge in that direction changes color. The maximum is attained for q at least two.|Bridge.along Bridge.essential_iff Bridge.neighbors Bridge.neighbor_count Bridge.sensitivity_max
eq:universal|Theorem 1, (2)|Every essential map|Any color type with decidable equality. Includes dimension zero. The fixed symbols may depend on the coordinate.|Universal.universal Universal.pick_symbols
eq:lift|Theorem 1, (3)|Four-row construction|Every integer alphabet size q at least two and every nonnegative k. Each allowed m gives an essential two-color surjection.|Lift.lift Lift.decoder Local.both_values Local.renumber_essential Local.renumber_bound
eq:attainable|Theorem 1, (4)|All positive dimensions|Existence for every positive dimension, including gaps between full address capacities.|Attainable.attainable
eq:interval|(5)|Logarithmic interval|Paper deduction. Take increasing logarithms of (2) and (4), then minimize. No separate real-analysis declaration.|Universal.universal Attainable.attainable
eq:address|(6)|Flags and data|Bit j means the sum in row j is nonzero modulo q. The index encodes four Boolean flags, lowest bit first.|Checksum.address Checksum.checkSum Checksum.flags Checksum.datum Checksum.paint
tab:gate|Table 1|Sixteen entries|Only the blank pattern uses the datum. The table displays the conditional definition and the risky counts. The individual counts are checked in Python.|Gate.gate Gate.risky Gate.blank Gate.gate_data Gate.gate_fixed
eq:risk|(7)|Two potentially changing rows|The next datum can be arbitrary. Two is attained at the blank pattern for both datum values.|Gate.gate_limit Gate.gate_tight Gate.blank_move
paint|Construction|Counting changed neighbors|Sensitive positions lie in the risky rows or at the selected datum. Each position contributes at most q minus one.|Cyclic.cancel Checksum.data_address Checksum.data_flags Checksum.control_flags Checksum.leaves_blank Switch.paint_bound Local.by_sites
data|Construction|Every coordinate matters|Balance rows separately. Any surjective decoder works. The ternary illustration uses the base-q decoder in the Python example.|Cyclic.plus_balance Checksum.base Checksum.address_base Checksum.flags_base Switch.paint_essential
eq:round|(8)|Rounding the dimension|The paper takes the first admissible k. Lean obtains a k with the same inequalities by induction on n.|Sizes.pick_size Sizes.round_size
threshold|Small n|Strict majority of zeros|For dimensions one through eight the two boundary layers cost at most five positions each.|Threshold.majority Threshold.majority_essential Threshold.majority_bound
eq:budget|(9)|Two counts of edges and masks|Combine the lower bound for each label with the upper bound for the sum. Use the label of minimum mass.|Universal.mass_bound Capacity.capacity Universal.universal
eq:branches|(10)|Next symbols and changes|The branch set keeps a fixed prefix. The union of moving sets allows changes from either end.|Tickets.roots Prefix.node Prefix.branches Tickets.hazard
eq:mass|(11)|Allowed masks and total mass|The number of masks at a root is the size of a product of allowed sets. Add over roots of the label.|Tickets.choices Tickets.tickets Box.count_box Capacity.mass
eq:slot|Lemma 1, (12)|One position at a time|Count both endpoints and add q minus two only at the edge label.|Tickets.charge Tickets.cover_main Tickets.cover_aux Tickets.slot_counts Digits.slot_bound Tickets.per_slot Tickets.charge_bound
eq:digit|(13)|Integer power comparison|Induct on the upper endpoint. The auxiliary decay estimate has its own induction.|Digits.decay Digits.digit
eq:prefix|Lemma 2, (14)|Weighted prefix descent|Follow a nonempty child of least mass until one word remains.|Prefix.low_child Prefix.descend Prefix.prefix_cost
eq:exclude|Lemma 3, (15)|Exclusion on a prefix|Normalize the incident word at its label. All symbols after the changed position are free.|Incident.incident Incident.flat Incident.normalize Incident.incident.excludes
eq:swap|Lemma 4, (16)|The two changes commute|The opposite prefix preserves each auxiliary pair. In the proof of owner_exists the equalities sj, sk, dj and dk give (16).|Owner.across Incident.incident.other Owner.double_flat Owner.owner_exists
owners|Assignment|Distinct endpoints|A largest incident label and its endpoint recover the root. Summing the injection over masks bounds the total.|Owner.owner_exists Capacity.per_mask Capacity.capacity
eq:binary|(17)|Binary consequence|Paper deduction. Set q to two and take k = floor((s - 3)/2). No separate asymptotic theorem.|Lift.lift Universal.universal
witness|Examples|Ternary checks|The ternary pulse and diagonal distinguish counting directions from counting neighbors. A further example checks a turn of two colors with a third color present.|Witness.two_neighbors Witness.two_directions Witness.diagonal_essential Witness.diagonal_onto Gate.ternary_turn
scope|Boundaries|Essentiality and the full graph|A constant map violates (2) if unused coordinates are counted. Ten binary words in five positions witness failure on a partial domain.|Witness.need_essential Partial.site Partial.distinct_sites Partial.all_sites_essential Partial.need_full_cube
bounds|Boundaries|Parameter limits|One symbol precludes essentiality. Dimension zero defeats (4). A decoder cannot select from zero slots. With k zero, 61 data bits defeat (3) without the capacity hypothesis.|Witness.need_alphabet Witness.need_dimension Limits.no_empty_decoder Limits.excessive_data"""
ROWS = [tuple(row.split("|")) for row in DATA.splitlines()]

def nodes(root,names):
    for code in names.split():
        stem,decl=code.split(".",1)
        path=f"lean/Hamming/{stem}.lean"
        lines=(root/path).read_text(encoding="utf8").splitlines()
        hits=[n+1 for n,t in enumerate(lines) if re.search(r"\b(?:def|abbrev|theorem) "+re.escape(decl)+r"(?=\s|$)",t)]
        if len(hits)!=1: raise ValueError("check source location "+code)
        yield path,hits[0],decl

def markdown(root):
    body=["# From the paper to Lean","",
          "The three claims of Theorem 1 are \x60Hamming.universal\x60, \x60Hamming.lift\x60 and \x60Hamming.attainable\x60. "
          "Open a source link to find its declaration. The equation numbers refer to the [paper](Minimum-sensitivity.pdf). "
          "The links use file and line numbers, including for private lemmas. "
          "In a local copy, search for the declaration name in the indicated file.","",
          "The [independent signatures](verification/Statements.lean) spell out the full quantifiers. "
          "The [check list](lean/Hamming.lean) requests an axiom report for every headline, model bridge and witness.","",
          "| Paper | Meaning and scope | Lean declaration sites |","|---|---|---|"]
    for key,label,title,detail,names in ROWS:
        links=" · ".join(f"[\x60{name}\x60]({p}#L{line})" for p,line,name in nodes(root,names))
        body.append(f"| {label} | **{title}.** {detail} | {links} |")
    body.extend(["","## Published model","",
       "Krotov, [version 2](https://arxiv.org/pdf/2412.04461v2#page=1), pp. 1–2 uses a coloring onto a finite set and one-symbol adjacency. "
       "The edge test is equivalent to essentiality there. On [p. 12, Theorem 3](https://arxiv.org/pdf/2412.04461v2#page=12), the local count is the number of differently colored neighbors, maximized over the full Hamming graph. "
       "All three bridge declarations above concern this graph. A finite range can be numbered. Restricting an arbitrary range to its image leaves every comparison unchanged.",
       "","The bounds concern the minimum with all coordinates essential. They impose no perfect-coloring, balance or monotonicity constraint. "
       "No separate formal claim is made about the literature, optimal constants, Python execution, or priority.",""])
    return "\n".join(body)
