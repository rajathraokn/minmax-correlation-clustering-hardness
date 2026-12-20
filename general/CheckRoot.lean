import Lean
import MinMaxPromise
import BlockYes
import BlockNo
import BlockInstall
import GrowingHard
import VertexObjective
import MinMax
import BlockUniform
import BlockQueryTime
import BlockCheckTime
import BlockInstance
import BlockMachine
import BlockInput
import BlockLabels
import BlockCheck
import BlockNodes
import BlockQuery
import BlockMass
import BlockTransfer
import BlockHonest
import DecodePad
import DecodeGuard
import DecodeSchedule
import DecodePorts
import DecodeProject
import DecodeSound
import DecodeComplete
import DecodeRate
import DecodeCNF
import DecodeCNFTime
import DecodeSize
import DecodeBudget
import ScanTime
import ScanConfigTime
import ScanProgram
import DecodeList
import DecodeMass
import DecodeAssignment
import DecodeNodes
import ScanPhase
import ScanAll
import ScanResidual
import ScanDegree
import ScanLayout
import ScanSpec
import ScanInstance
import NandSentinel
import NandSentinelTime
import ScalarScan
import PlaneJets
import PlaneDrop
import PlaneExponent
import PlaneTarget
import PlaneSubst
import PlaneDeriv
import PlanePolynomial
import PlaneLeading
import PlaneSound
import NandScan
import NandScanTime
import NandSum
import NandSumTime
import PlaneLift
import PlaneBranch
import PlaneFan
import PlaneCoverage
import PlaneSurvive
import PlaneCertificate
import PlaneBox
import PlaneIndex
import PlaneSize
import ScalarBi
import NandDot
import NandColumn
import NandColumnTime
import NandLayer
import NandLayerTime
import PlaneParam
import PlaneResolve
import PlaneList
import PlaneTail
import PlaneShift
import PlaneMatch
import PlaneOracle
import PlaneFinish
import ScalarRows
import LineLowError
import ScalarProgram
import ScalarRepair
import ScalarQuery
import ScalarAccept
import GridEval
import ScalarCheck
import LineAnchors
import LinePencil
import ScalarView
import LineJohnson
import GridRate
import GridPower
import GridNodes
import GridIdeal
import LineVerifier
import ViewProgram
import Alphabet
import ComposeVerifier
import Regularize
import LastStage
import ListFinish
import FieldBits
import FieldTime
import FieldWidth
import OnePassPlan
import PadFit
import OnePass
import StarBound
import CircuitSource
import WitnessData
import FirstCircuit
import SampledData
import CircuitDecoder
import SampleRows
import Separated
import SplitExample

open Lean General.Compressed in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``bad_shifts, ``descend, ``cascade, ``budget_le, ``deletion_tree, ``table_list,
               ``list_decode, ``system, ``meet, ``exact_gap, ``scale_poly, ``scale_gap, ``scale_large,
               ``order_bound, ``record_bound, ``in_words, ``dictionary_length, ``compressed_reduction,
               ``real_gap, ``plan_exists, ``conditional_hardness, ``graph_gap,
               ``conditional_root_hardness, ``implementation_hardness,
               ``treeRun_spec, ``run_ready, ``generated_same, ``source_scale_large,
               ``dynamic_eq, ``dynamic_poly, ``resolve_poly, ``packet_eq, ``back_poly,
               ``back_correct, ``run_gap, ``run_time, ``front_hardness, ``pad_value,
               ``code_exists, ``Repeated.source, ``Repeated.four,
               ``exclude_poly, ``exclude_eq, ``join_poly, ``join_eq, ``assemble_poly,
               ``assemble_eq, ``packet_time, ``tables_hardness, ``tuples_mem,
               ``tuples_length, ``tuples_poly, ``tuples_scale, ``cube_poly,
               ``CompareTime.rows, ``canon_poly, ``canon_eq, ``cube_canon,
               ``slotRows_poly, ``slot_canon, ``testAdditions_poly, ``testAdditions_iff,
               ``allQueries_poly, ``allQueries_eq, ``parseTests_eq, ``unary_scale,
               ``treeMachine_poly, ``treeMachine_eq, ``treeBatch_poly, ``treeBatch_canon,
               ``directKeys_mem, ``base_poly, ``tables_time, ``layers_poly, ``start_time,
               ``liftWord_eq, ``liftWord_poly, ``liftKey_eq, ``liftKey_poly,
               ``shiftKeys_mem, ``shiftKeys_poly, ``stage_space, ``stage_bound,
               ``advance_poly, ``advance_eq, ``stage_full, ``cascade_poly, ``cascade_time,
               ``ofFn_blocks, ``Code.blocks, ``product_size, ``BaseGames.repeat,
               ``productArcs_eq, ``productArcs_poly, ``BaseGames.product_poly,
               ``weight_row, ``weight_sum_le, ``collision_le_value, ``value_sq_le_collision,
               ``weight_cons, ``collision_succ, ``seed_round, ``seed_purify, ``seed_bound,
               ``amplitude_dot, ``signal_sq, ``signal_dot, ``collision_step, ``collision_pow,
               ``small_value_pow, ``BaseGames.smallValue,
               ``uniform_graph, ``base_hardness, ``growing_approx_implies_P_eq_NP,
               ``paddedSize_large, ``paddedSize_length, ``paddedSize_poly, ``unary_sourceG,
               ``denominator_poly, ``bitBudget_poly, ``SingleCopy.edge_bound, ``SingleCopy.base,
               ``SingleCopy.base_time, ``SingleCopy.hardness, ``SingleCopy.approx_implies_P_eq_NP,
               ``ViewTest.edges_length, ``ViewTest.counted, ``ViewTest.wellFormed,
               ``ViewTest.complete, ``ViewTest.sound, ``ViewTest.edges_arcData_eq,
               ``ViewTest.tables_general, ``ViewTest.labels_poly, ``ViewTest.tables_poly,
               ``ViewTest.available_iff, ``ViewTest.repair_valid, ``ViewTest.totalize_yes,
               ``ViewTest.totalize_no, ``ViewTest.repair_word, ``ViewTest.available_poly,
               ``ViewTest.repairWord_poly, ``rejectGame_sound, ``rejectGame_poly,
               ``LocalVerifier.repaired_eq, ``LocalVerifier.repaired_poly,
               ``LocalVerifier.output_yes, ``LocalVerifier.output_no, ``LocalVerifier.output_poly,
               ``LocalVerifier.singleCopy, ``ViewTest.score_eq, ``ViewTest.expand_score,
               ``ViewTest.expand_yes, ``aggregate_fibers, ``fiber_bound, ``ViewTest.expand_no,
               ``fieldSize_bounds, ``fieldSize_distance, ``fieldSize_poly, ``horner_poly,
               ``residue_lt, ``Fingerprint.poly_injective, ``Fingerprint.eval_poly,
               ``fingerprint_separated, ``embed_separated, ``embed_alphabet, ``embed_eq,
               ``embedWord_poly, ``shorten_separated, ``shorten_alphabet,
               ``LocalVerifier.readCode_eq, ``LocalVerifier.coded_query, ``LocalVerifier.readCode_poly,
               ``LocalVerifier.modulus_poly, ``LocalVerifier.reduceAlphabet,
               ``LocalVerifier.reduced_alphabet, ``LocalVerifier.reduced_slots,
               ``LocalVerifier.finishAlphabet, ``Decoder.claimed_eq, ``Decoder.hits_le,
               ``Decoder.one_coin, ``Decoder.route_sum, ``Decoder.regular_count,
               ``Decoder.composed_score, ``Decoder.inner_proofs, ``Decoder.inner_blocks,
               ``Decoder.packed_views, ``Decoder.composed_yes, ``Decoder.listSound_of_tape,
               ``PortMachine.split_poly, ``PortMachine.readAt_poly, ``PortMachine.readAt_eq,
               ``PortMachine.accept_poly, ``Decoder.composed_no, ``PortMachine.compose, ``mixing_labels,
               ``ViewTest.spread_yes, ``ViewTest.spread_regular, ``ViewTest.realizes_turns,
               ``ViewTest.spread_no, ``ViewTest.spread_query_poly, ``ViewTest.incoming_poly,
               ``ViewTest.reversePort_poly, ``ViewTest.spread_read_poly, ``ViewTest.numbering,
               ``ViewTest.rotate_realizes, ``ViewTest.occurrences_poly, ``ViewTest.rotate_poly,
               ``portEquiv, ``runWalk_eq, ``powered_numbered, ``words_poly, ``degree_poly,
               ``powered_poly, ``base_pos, ``expansion_nonneg, ``expansion_lt_one,
               ``base_numbered, ``baseStep_poly, ``walk_error, ``walk_degree_bound,
               ``walkLength_poly, ``walk_budget, ``Wiring.query_poly, ``Wiring.route_poly,
               ``Wiring.back_poly, ``Wiring.regular, ``Wiring.yes, ``Wiring.no,
               ``LocalVerifier.wired, ``arithmeticWalk, ``wireDegree_bound,
               ``wire_numbered, ``regularWiring, ``LocalVerifier.regularize,
               ``LocalVerifier.regularized_slots, ``short_pack, ``Decoder.short_packs,
               ``shortSlice_poly, ``shortBlock_poly, ``Wiring.key_poly, ``Wiring.machine,
               ``Wiring.compose, ``log_scale_bound, ``stageRate_poly, ``stageRate_succ,
               ``stageRate_large, ``fixed_depth, ``stage_error, ``cube_degree, ``stage_fit,
               ``final_fit, ``stage_sound, ``StageOuter.wiring, ``StageOuter.finish,
               ``LocalVerifier.outer, ``listRate_poly, ``OuterTest.wiring, ``list_degree,
               ``list_fit, ``list_final_fit, ``list_sound, ``OuterTest.finishList,
               ``fieldBits_short, ``fieldBits_eq, ``fieldBits_separated, ``fieldBits_alphabet,
               ``testBitRow_poly, ``residue_poly, ``fieldWord_poly,
               ``decoderSize_log, ``decoderSize_le, ``decoderSize_poly,
               ``pow_le_two_pow_eventually, ``log_padded_le_rate, ``pad_covers,
               ``le_denominator, ``pad_covers_large_A, ``field_width_core, ``field_width,
               ``OnePassPlan.size_poly, ``OnePassPlan.size_le, ``decoder_polylog,
               ``decoder_polylog_le, ``decoder_error, ``outer_rate_bound,
               ``decoderSize_bounds, ``decoderSize_bounds_large_A,
               ``fieldWord_ofFn, ``OuterTest.fieldRead_poly, ``OuterTest.compress,
               ``OuterTest.compress_short, ``OuterTest.compress_alphabet, ``OuterTest.compress_slots,
               ``OnePassPlan.exists_plan, ``OnePassPlan.symbol_fit, ``OnePassPlan.list_fit,
               ``OnePassPlan.block_fit, ``OnePassPlan.bitsNeeded_poly, ``OnePassPlan.compact_short,
               ``OnePassPlan.compact_error, ``Decoder.restrict_decode, ``Decoder.restrict_short,
               ``Decoder.tapeSound_mono, ``Decoder.restrict_sound, ``Decoder.restrict_encodes,
               ``shortWord_iff, ``shortWord_poly, ``Inner.guard_decode, ``InnerMachine.guard,
               ``Ingredients.verifier, ``Ingredients.singleCopy, ``one_pass_source,
               ``Decoder.rows_of_tape, ``Decoder.rows_global, ``Decoder.composed_no_rows,
               ``Decoder.rows_mono, ``Decoder.restrict_rows, ``Decoder.rows_of_project,
               ``Decoder.encodesShort_of_project, ``DecoderData.ofProjection,
               ``Decoder.combine_lists, ``Decoder.exists_selectors_aux, ``Decoder.selectors_of_card_le,
               ``Decoder.combine_lists_of_card_le, ``Decoder.rowCost_anti, ``Decoder.rowCost_nonneg,
               ``Decoder.project_of_shared, ``Decoder.list_bound, ``Decoder.candidates_of_separated,
               ``Decoder.selector_length, ``Decoder.project_at_rate,
               ``sampler_bound, ``modSampler_fiber, ``modSampler_bound,
               ``Decoder.sample_rows, ``Decoder.shared_of_sampling,
               ``SplitExample.general_fixed_label_covered, ``SplitExample.general_uncovered,
               ``NandCode.wires_pad, ``NandCode.pad_poly, ``NandCode.wf_pad, ``NandCode.prefix_value,
               ``NandCode.output_pad, ``NandCode.padEquiv, ``NandCode.Recognizes.pad,
               ``LocalCircuit.padded_poly, ``LocalCircuit.padded_spec,
               ``Decoder.projectYes_of_circuit, ``Decoder.projectSound_of_circuit,
               ``Decoder.Flip.compare, ``Decoder.Flip.upper, ``Decoder.Flip.mass_labels,
               ``Decoder.Flip.project, ``Decoder.Flip.at_rate, ``Decoder.Star.flip,
               ``Decoder.Star.perfect, ``Decoder.Star.sound, ``Decoder.Star.length_fit,
               ``StarGame.output_iff, ``StarGame.decode_iff, ``StarGame.decode_test,
               ``StarGame.part_extend, ``StarGame.pack_pad, ``StarGame.pack_extract, ``StarGame.part_pack,
               ``StarGame.star, ``StarGame.packs, ``StarGame.project_yes, ``StarGame.project_no,
               ``StarGame.partial_proj_bound_ext, ``StarGame.partial_proj_bound,
               ``StarMachine.query_poly, ``StarMachine.check_poly, ``StarMachine.check_eq, ``StarMachine.compile,
               ``tagged_injective, ``StarPrimitives.time, ``StarPrimitives.spec, ``StarPrimitives.machine,
               ``StarData.rate, ``StarData.fits, ``StarData.data, ``StarData.ingredients, ``StarData.singleCopy, ``StarData.source,
               ``Sampling.avg_unit, ``Sampling.avg_mono_add, ``Sampling.two_stage_composition,
               ``Sampling.budget_pos, ``Sampling.width, ``Sampling.average_mod, ``Sampling.rectangle,
               ``StarShape.expand, ``StarShape.yes, ``StarShape.no, ``ShapeMachine.row_poly, ``ShapeMachine.edge_poly,
               ``ShapeMachine.budget_poly, ``ShapeMachine.expand, ``SampledData.large, ``SampledData.positive,
               ``SampledData.regular, ``SampledData.singleCopy, ``SampledData.source,
               ``StarGame.visible, ``StarPrimitives.key_time, ``StarPrimitives.input_time, ``StarPrimitives.visible,
               ``NandCode.Witness.pad, ``StarGame.coord_lt, ``StarGame.prefix_bound,
               ``StarGame.visible_yes, ``StarGame.visible_no, ``WitnessData.restrict, ``WitnessData.singleCopy,
               ``NandCode.gate_eq, ``NandCode.block_wf, ``NandCode.block_result,
               ``NandCode.checks_succ, ``NandCode.checks_length, ``NandCode.checks_wf, ``NandCode.checks_correct,
               ``NandCode.enforce_size, ``NandCode.enforce_wf, ``NandCode.start_result, ``NandCode.enforce_output,
               ``NandCode.block_time, ``NandCode.checks_time, ``NandCode.enforce_poly,
               ``NandCode.repeat_size, ``NandCode.pair_in_range, ``NandCode.pair_at, ``NandCode.repeat_accept,
               ``NandCode.uniform_bits, ``NandCode.FirstCopy.certify, ``NandCode.repeat_time,
               ``FirstCircuit.build_time, ``FirstCircuit.build_spec,
               ``StarShape.circuit_bound, ``CircuitSource.rate, ``CircuitSource.fit,
               ``CircuitSource.witness, ``CircuitSource.ingredients, ``CircuitSource.singleCopy, ``CircuitSource.source,
               ``NandCode.enforce_wires_wf, ``NandCode.trace_length, ``NandCode.enforce_trace,
               ``NandCode.shift_size, ``NandCode.wire_append, ``NandCode.step_shift, ``NandCode.foldl_shift,
               ``NandCode.gates_shift, ``NandCode.shift_wf, ``NandCode.shift_trace,
               ``NandCode.offset_eq, ``NandCode.visible_le, ``NandCode.first_size, ``NandCode.first_lt,
               ``NandCode.first_range, ``NandCode.first_iff, ``NandCode.ofFn_surj, ``NandCode.glue_split,
               ``NandCode.copy_read, ``NandCode.symbol_of_read, ``NandCode.Evaluates.first,
               ``NandCode.shift_time, ``NandCode.first_time, ``NandCode.first_cost,
               ``evaluator_le, ``compiler_le, ``field_cost, ``port_cost, ``OnePassPlan.twice_list,
               ``OnePassPlan.logN_large, ``OnePassPlan.port_bounds, ``NandCode.Evaluates.spread,
               ``ViewProgram.route_time, ``ViewProgram.copies_time, ``ViewProgram.suffix,
               ``ViewProgram.check_time, ``ViewProgram.check_spec, ``ViewProgram.check_size, ``ViewProgram.first,
               ``LineTest.heavy_bound, ``LineTest.mask_lt, ``LineTest.masked_bound, ``LineTest.Weak.extra,
               ``LineTest.affineSeed, ``LineTest.preserve, ``LineTest.masked_total, ``LineTest.hit_nonneg,
               ``LineTest.charge, ``LineTest.mass_le, ``LineTest.agreement, ``LineTest.root_count,
               ``LineTest.hit_sum, ``LineTest.grid_bound, ``LineTest.grid_mass, ``LineTest.sound,
               ``LineTest.mem_code, ``LineTest.zero_count, ``LineTest.separation, ``LineTest.code_sep,
               ``LineTest.far_monomial, ``LineTest.normalize, ``LineTest.Low.sub, ``LineTest.diff_of_node,
               ``LineTest.patch_eq, ``LineTest.patch_sound, ``LineTest.Low.add, ``LineTest.Low.scale,
               ``LineTest.affine, ``LineTest.substitute, ``LineTest.patch_row, ``LineTest.patch_col, ``LineTest.node_diff,
               ``ClauseField.term_zero, ``ClauseField.sat_iff, ``ClauseField.three_iff,
               ``ClauseField.residual_ne, ``ClauseField.residual_bound, ``LineTest.exceptional_rate,
               ``LineTest.sat_sound, ``LineTest.Nodes.complete, ``LineTest.Nodes.robust,
               ``ClauseField.residual_grid, ``ClauseField.residual_degree, ``ClauseField.grid_certificate,
               ``ClauseField.eval_tagBasis, ``ClauseField.eval_combine, ``ClauseField.totalDegree_combine,
               ``ClauseField.extend_degree, ``ClauseField.extend_at, ``ClauseField.eval_comp,
               ``LineTest.Forced.at_node, ``LineTest.Forced.axis_low, ``LineTest.Forced.forced_zero, ``LineTest.Forced.nodes,
               ``ClauseField.entry_surj, ``ClauseField.Layout.retrieve, ``ClauseField.three_terms,
               ``ClauseField.Layout.selector_degree, ``ClauseField.Layout.selector_grid,
               ``ClauseField.Layout.equation_eval, ``ClauseField.Layout.at_clause, ``ClauseField.Layout.satisfying,
               ``ClauseField.slice_degree, ``ClauseField.slice_at, ``ClauseField.Layout.packed_at, ``ClauseField.Layout.read_at,
               ``ClauseField.Layout.perfect, ``ClauseField.Layout.witness, ``ClauseField.Layout.forced,
               ``ClauseField.capacity, ``ClauseField.point_count, ``ClauseField.input_counts, ``ClauseField.layout,
               ``ClauseField.side_time, ``ClauseField.dim_time, ``ClauseField.separate,
               ``ClauseField.Layout.nodes, ``ClauseField.gridNodes, ``ClauseField.tape_count,
               ``ClauseField.degree_bounds, ``ClauseField.rows_time, ``ClauseField.scalarPrime_time,
               ``ClauseField.scalar_bounds, ``ClauseField.scalarNodes, ``ClauseField.scalar_tapes,
               ``LineTest.lineParam_injective, ``LineTest.card_same_support,
               ``LineTest.exists_fiber_argmax, ``LineTest.sum_le_card_mul_sum_max,
               ``LineTest.zero_charge, ``LineTest.weak_of_geometric, ``LineTest.Nodes.geometric,
               ``ClauseField.scalar_rate, ``ClauseField.reserve, ``ClauseField.scalar_robust, ``ClauseField.scalar_outer,
               ``ClauseField.val_fin, ``ClauseField.fin_val, ``ClauseField.digit_at, ``ClauseField.index_val,
               ``ClauseField.slot_val, ``ClauseField.power_time, ``ClauseField.space_time, ``ClauseField.tapes_time, ``ClauseField.slots_time,
               ``ClauseField.block_bit, ``ClauseField.unpack_pack, ``ClauseField.recover_symbol, ``ClauseField.output_symbol,
               ``ClauseField.width_time, ``ClauseField.value_time, ``ClauseField.output_time,
               ``BitTable.check_at, ``BitTable.query_at, ``BitTable.answer_at, ``BitTable.yes, ``BitTable.range_equiv, ``BitTable.no,
               ``ClauseField.matrix_yes, ``ClauseField.matrix_no, ``ClauseField.width_bound,
               ``ClauseField.read_spec, ``ClauseField.read_time, ``ClauseField.scalarTest,
               ``LineTest.low_roots, ``LineTest.sharp_list, ``LineTest.ambiguous, ``LineTest.weak_johnson,
               ``LineTest.pencil_sum, ``LineTest.pencil_nonzero, ``LineTest.pencil_transfer,
               ``Residues.cast_mod, ``Residues.cast_sub, ``Residues.cast_mul, ``Residues.cast_total, ``Residues.cast_product,
               ``Residues.equal, ``Residues.cast_inverse, ``Residues.sub_time, ``Residues.mul_time, ``Residues.fold_time,
               ``Residues.total_time, ``Residues.product_time, ``Residues.inverse_time, ``Residues.basis_time,
               ``Residues.interp_time, ``Residues.fits_time, ``Residues.cast_basis, ``Residues.cast_interp, ``Residues.fits_iff,
               ``ClauseField.degrees_time, ``ClauseField.proofDegree_time, ``ClauseField.widthOK_time,
               ``ClauseField.scalar_row, ``ClauseField.degrees_spec, ``ClauseField.degrees_iff,
               ``ClauseField.checks_time, ``ClauseField.check_split, ``ClauseField.accept_time,
               ``LineTest.rebase, ``LineTest.direction_count, ``LineTest.sum_directions, ``LineTest.incidence,
               ``LineTest.sum_support, ``LineTest.point_first, ``LineTest.point_mass, ``LineTest.anchor_at,
               ``LineTest.trim_loss, ``LineTest.many_anchors, ``LineTest.dense_anchors,
               ``Residues.digit_eq, ``Residues.basis_fin, ``Residues.cast_grid, ``Residues.digit_time, ``Residues.grid_time,
               ``ClauseField.pointArg_eq, ``ClauseField.grid_cap, ``ClauseField.point_time, ``ClauseField.atGrid_time,
               ``ClauseField.flag_time, ``ClauseField.markedSlot_time, ``ClauseField.lit_time, ``ClauseField.slope_time,
               ``ClauseField.offsetValue_time, ``ClauseField.vars_time, ``ClauseField.addrValue_time,
               ``ClauseField.flag_eq, ``ClauseField.lit_eq, ``ClauseField.absent, ``ClauseField.slope_eq, ``ClauseField.offset_eq, ``ClauseField.addr_eq,
               ``ClauseField.lhs_time, ``ClauseField.rhs_time, ``ClauseField.verify_time, ``ClauseField.embed_eq, ``ClauseField.eqn_correct,
               ``ClauseField.marked_val, ``ClauseField.residual_eq, ``ClauseField.residual_time, ``ClauseField.scalar_accept_time,
               ``ClauseField.number_eq, ``ClauseField.number_time, ``ClauseField.nodeCoord_time, ``ClauseField.marked_eq, ``ClauseField.nodeCoord_eq,
               ``ClauseField.marked_interp, ``ClauseField.marked_nodal, ``ClauseField.scalar_axis, ``ClauseField.scalar_scale,
               ``ClauseField.shift_eq, ``ClauseField.shift_time, ``ClauseField.coordinate_time, ``ClauseField.coordinate_eq,
               ``ClauseField.queryIndex_time, ``ClauseField.queryIndex_eq, ``ClauseField.scalar_query_time, ``ClauseField.uniformOuter,
               ``LineTest.few_conflicts, ``LineTest.join_support, ``LineTest.param_line, ``LineTest.correct_at,
               ``LineTest.anchors_large, ``LineTest.kept_agree, ``LineTest.anchor_agreement,
               ``LineTest.score_triangle, ``LineTest.geometric_of_repair,
               ``ClauseField.scalar_losses, ``ClauseField.line_of_repair, ``ClauseField.repairedOuter,
               ``NandCode.seed_wf, ``NandCode.select_wf, ``NandCode.seed_wire, ``NandCode.select_wire,
               ``NandCode.seed_time, ``NandCode.select_time, ``NandCode.reads_succ, ``NandCode.lookup_succ,
               ``NandCode.lookup_length, ``NandCode.lookup_wf, ``NandCode.lookup_wire, ``NandCode.bank_succ,
               ``NandCode.bank_length, ``NandCode.bank_wf, ``NandCode.port_lt, ``NandCode.bank_wire,
               ``NandCode.install_size, ``NandCode.install_wf, ``NandCode.install_accept, ``NandCode.install_wire,
               ``NandCode.lookup_time, ``NandCode.bank_time, ``NandCode.install_time, ``NandCode.portAt_time,
               ``ClauseField.addr_le, ``ClauseField.bit_index, ``ClauseField.entryBit_spec, ``ClauseField.addr_time,
               ``ClauseField.entryBit_time, ``ClauseField.answerCode_time, ``ClauseField.answerPort_time, ``ClauseField.rowProgram,
               ``ClauseField.scalar_program, ``ClauseField.scalar_cost, ``ClauseField.answer_cost, ``ClauseField.alphabet_time,
               ``ClauseField.alphabet_pos, ``ClauseField.compiled_time, ``ClauseField.compiled_cost, ``ClauseField.liftPower,
               ``ClauseField.scalarProgram,
               ``LineTest.miss, ``LineTest.miss_pos, ``LineTest.miss_path, ``LineTest.miss_bound,
               ``LineTest.mix, ``LineTest.predict, ``LineTest.mix_swap, ``LineTest.predict_swap,
               ``LineTest.predict_compare, ``LineTest.errors, ``LineTest.predict_pairs, ``LineTest.consensus,
               ``LineTest.consensus_close, ``LineTest.defect, ``LineTest.noise, ``LineTest.surface_swap,
               ``LineTest.surface_bound, ``LineTest.row_mass, ``LineTest.column_mass, ``LineTest.double_swap,
               ``LineTest.exact_identity, ``LineTest.eval_basis_sum, ``LineTest.interpolate_line, ``LineTest.tensor,
               ``LineTest.radial, ``LineTest.cut, ``LineTest.cut_degree, ``LineTest.radial_degree,
               ``LineTest.radial_eval, ``LineTest.cut_eval, ``LineTest.cut_code, ``LineTest.all_lines_code,
               ``LineTest.low_mix, ``LineTest.point_noise, ``LineTest.line_noise, ``LineTest.errors_le,
               ``LineTest.low_error,
               ``LineTest.off_row, ``LineTest.plane_lift, ``LineTest.cost, ``LineTest.best_row,
               ``LineTest.localLoss, ``LineTest.plane_average, ``LineTest.noiseBudget, ``LineTest.repair_of_planar,
               ``ClauseField.repair_of_planes, ``ClauseField.planarOuter, ``LineTest.line_variance, ``LineTest.sampler,
               ``LineTest.directionWeight, ``LineTest.direction_bounds, ``LineTest.poor, ``LineTest.few_poor,
               ``LineTest.plane_center, ``LineTest.surprise, ``LineTest.surprise_cost, ``LineTest.local_to_plane,
               ``LineTest.rowBudget, ``LineTest.planar_of_rows, ``ClauseField.sampler_size, ``ClauseField.planar_of_scalar_rows,
               ``ClauseField.rowsOuter,
               ``LineTest.Low.change, ``LineTest.align, ``LineTest.on_constant, ``LineTest.resolve_line,
               ``LineTest.BiLow.row, ``LineTest.BiLow.col, ``LineTest.bi_separation, ``LineTest.explanations,
               ``LineTest.explanation_count, ``LineTest.thin, ``LineTest.fragile, ``LineTest.few_fragile,
               ``LineTest.pair_average, ``LineTest.pair_loss, ``LineTest.select_explanation, ``LineTest.plane_line,
               ``LineTest.explained_loss, ``LineTest.pull_reply, ``LineTest.slope_image, ``LineTest.pull_table,
               ``LineTest.rows_of_bivariate,
               ``LineTest.rich, ``LineTest.rich_nonneg, ``LineTest.slopeWord, ``LineTest.votes,
               ``LineTest.LineRoom.of_mass, ``LineTest.plane_size, ``LineTest.plane_room,
               ``ClauseField.rows_of_prime, ``ClauseField.line_of_prime, ``ClauseField.primeOuter,
               ``NandCode.accumulate, ``NandCode.accumulate_wf, ``NandCode.accumulate_wire, ``NandCode.dot,
               ``NandCode.dot_succ, ``NandCode.dot_length, ``NandCode.dot_wf, ``NandCode.dot_wire,
               ``NandCode.columnCost, ``NandCode.column, ``NandCode.column_length, ``NandCode.column_wf, ``NandCode.column_wire,
               ``NandCode.accumulate_time, ``NandCode.dot_time, ``NandCode.columnCost_time, ``NandCode.column_time,
               ``NandCode.layer, ``NandCode.outlet, ``NandCode.layer_succ, ``NandCode.layer_length, ``NandCode.layer_wf,
               ``NandCode.outlet_lt, ``NandCode.layer_wire, ``NandCode.outlet_time, ``NandCode.layer_time,
               ``NandCode.cursor, ``NandCode.reg, ``NandCode.scan, ``NandCode.travel, ``NandCode.cursor_succ,
               ``NandCode.reg_lt, ``NandCode.scan_succ, ``NandCode.scan_length, ``NandCode.scan_wf, ``NandCode.scan_state,
               ``NandCode.cursor_time, ``NandCode.reg_time, ``NandCode.scan_time, ``NandCode.address, ``NandCode.addTerm,
               ``NandCode.travel_total, ``NandCode.sum_wire, ``NandCode.interp_wire, ``NandCode.sum_time, ``NandCode.interp_time,
               ``LineTest.liftRoot, ``LineTest.lift_map, ``LineTest.lift_close, ``LineTest.lift_coeff,
               ``LineTest.ray, ``LineTest.ray_eq, ``LineTest.cut_ray, ``LineTest.branch, ``LineTest.branch_line,
               ``LineTest.coord, ``LineTest.centered, ``LineTest.centered_low, ``LineTest.through, ``LineTest.through_coord,
               ``LineTest.fan_line, ``LineTest.fan_score, ``LineTest.fan_explained, ``LineTest.survives, ``LineTest.strikes,
               ``LineTest.vote_count, ``LineTest.total_strikes, ``LineTest.explain_fan, ``LineTest.bi_of_roots,
               ``LineTest.graphEval, ``LineTest.box_kernel, ``LineTest.box_weight, ``LineTest.series_unique,
               ``LineTest.sliceValue, ``LineTest.slice_nonzero, ``LineTest.graph_slices, ``LineTest.first_unique, ``LineTest.select_index,
               ``LineTest.restrictJet, ``LineTest.Jets.exceptions, ``LineTest.Jets.start, ``LineTest.Jets.drop_slope,
               ``LineTest.Jets.fan, ``LineTest.bi_of_jets, ``ClauseField.box_budget, ``ClauseField.prime_of_graph,
               ``LineTest.translateAt, ``LineTest.affineRay, ``LineTest.affineRay_eq, ``LineTest.affineRay_degree, ``LineTest.affineRay_eval,
               ``LineTest.atPoint, ``LineTest.restrictEq, ``LineTest.restrict_eval, ``LineTest.Bounded.iter, ``LineTest.restrict_degree,
               ``LineTest.jetsOf, ``LineTest.jets_low, ``LineTest.jets_along, ``LineTest.piece, ``LineTest.assemble,
               ``LineTest.piece_eval, ``LineTest.assemble_eval, ``LineTest.piece_degree, ``LineTest.assemble_coeff, ``LineTest.assemble_bounded,
               ``LineTest.assemble_ne, ``LineTest.top_formula, ``LineTest.vertical, ``LineTest.piece_detect, ``LineTest.leading_point,
               ``ClauseField.graph_jets, ``ClauseField.prime_test, ``ClauseField.scalar_sound, ``ClauseField.verifiedOuter,
               ``ClauseField.verifiedProgram,
               ``NandCode.extended_read, ``NandCode.extended_mod, ``NandCode.advance, ``NandCode.extended_travel,
               ``NandCode.sentinel, ``NandCode.sentinel_size, ``NandCode.sentinel_wf, ``NandCode.sentinel_output,
               ``NandCode.sentinel_time, ``ClauseField.scan_cost, ``ClauseField.AcceptanceScan.code, ``ClauseField.AcceptanceScan.machine,
               ``ClauseField.AcceptanceScan.program, ``ClauseField.verifiedScan, ``ClauseField.scan_exponent,
               ``ClauseField.Scan.addr_ok,
               ``ClauseField.Scan.step_ok,
               ``ClauseField.Scan.phases,
               ``ClauseField.Scan.residual_run,
               ``ClauseField.Scan.degree_run,
               ``ClauseField.Scan.Data.length_le,
               ``ClauseField.Scan.Data.data_pass,
               ``ClauseField.Scan.Data.degrees_pass,
               ``ClauseField.Scan.Data.residual_pass,
               ``ClauseField.Scan.fits,
               ``ClauseField.Scan.config_spec,
               ``ClauseField.Scan.Uniform.addr_time,
               ``ClauseField.Scan.Uniform.step_time,
               ``ClauseField.Scan.config_time,
               ``ClauseField.Scan.ready_time,
               ``ClauseField.acceptance,
               ``ClauseField.verifiedView,
               ``ClauseField.verifiedFirst,
               ``LineTest.common_list,
               ``LineTest.decode_mass,
               ``ClauseField.toBool_ok,
               ``ClauseField.Layout.extract_ok,
               ``ClauseField.Layout.residual_at_inputs,
               ``LineTest.Forced.extra,
               ``ClauseField.Layout.identity_bits,
               ``ClauseField.Layout.decoder_sound,
               ``ClauseField.Layout.encode_solution,
               ``ClauseField.Layout.decoder_complete,
               ``ClauseField.node_space,
               ``ClauseField.scalar_decoder,
               ``NandCode.mentions,
               ``NandCode.formula_width,
               ``NandCode.constraints_iff,
               ``NandCode.formula_forward,
               ``NandCode.formula_backward,
               ``NandCode.formula_time,
               ``NandCode.formula_counts,
               ``NandCode.formula_layout,
               ``ClauseField.inner_log,
               ``ClauseField.inner_grid,
               ``ClauseField.inner_symbol,
               ``ClauseField.inner_budget,
               ``ClauseField.usable_time,
               ``ClauseField.usable_yes,
               ``ClauseField.Layout.local_equation,
               ``ClauseField.forced_local,
               ``ClauseField.local_padding,
               ``ClauseField.checkMachine,
               ``ClauseField.reject_sound,
               ``ClauseField.BlockDecoder.ingredients,
               ``ClauseField.BlockDecoder.source,
               ``ClauseField.BlockPlan.positive,
               ``ClauseField.BlockPlan.coins_time,
               ``ClauseField.BlockPlan.reads_time,
               ``ClauseField.BlockPlan.block_time,
               ``ClauseField.BlockPlan.bits_time,
               ``ClauseField.BlockPlan.instance_time,
               ``NandCode.Witness.requested,
               ``NandCode.Witness.accept_inputs,
               ``NandCode.Witness.recover_view,
               ``Decoder.project_of_blocks,
               ``ClauseField.BlockInput.Valid.node_eq,
               ``ClauseField.BlockInput.Valid.ask_eq,
               ``ClauseField.BlockInput.Valid.decode_eq,
               ``ClauseField.BlockInput.Valid.read_eq,
               ``ClauseField.BlockInput.store_eq,
               ``ClauseField.BlockInput.Valid.count_le,
               ``ClauseField.BlockInput.Valid.sound,
               ``ClauseField.BlockInput.Valid.complete,
               ``ClauseField.BlockInput.Uniform.ask_time,
               ``ClauseField.BlockInput.Uniform.read_time,
               ``ClauseField.BlockInput.Uniform.check_time,
               ``ClauseField.BlockInput.compareGuess_eq,
               ``ClauseField.BlockPlan.uniform,
               ``ClauseField.BlockPlan.valid,
               ``ClauseField.BlockPlan.fit,
               ``ClauseField.BlockPlan.inner,
               ``ClauseField.BlockPlan.machine,
               ``ClauseField.BlockPlan.projects_yes,
               ``ClauseField.BlockPlan.projects_no,
               ``ClauseField.BlockPlan.installed_eq,
               ``ClauseField.BlockPlan.yes,
               ``ClauseField.BlockPlan.no,
               ``ClauseField.BlockPlan.decoder,
               ``ClauseField.BlockPlan.singleCopy,
               ``growing_hardness,
               ``subroot_approx_implies_P_eq_NP,
               ``cost_iff_vertexMax,
               ``optimum_exact,
               ``exact_iff_vertexOpt,
               ``minmax_hardness,
               ``minmax_approx_implies_P_eq_NP,
               ``minmaxGap,
               ``minmax_reduction,
               ``minmax_promise_npHard] do
    let axs ← collectAxioms decl
    let extra := axs.toList.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do throwError "{decl} uses {extra}"
    logInfo m!"{decl} checked with {axs.toList}"

#check General.Compressed.graph_gap
#check General.Compressed.implementation_hardness
#check General.Compressed.run_gap
#check General.Compressed.front_hardness
#check General.Compressed.tables_hardness
#check General.Compressed.small_value_pow
#check General.Compressed.BaseGames.smallValue
#check General.Compressed.uniform_graph
#check General.Compressed.base_hardness
#check General.Compressed.growing_approx_implies_P_eq_NP
#check General.Compressed.SingleCopy.hardness
#check General.Compressed.SingleCopy.approx_implies_P_eq_NP
#check General.Compressed.LocalVerifier.singleCopy
#check General.Compressed.ViewTest.expand_no
#check General.Compressed.LocalVerifier.reduceAlphabet
#check General.Compressed.LocalVerifier.reduced_alphabet
#check General.Compressed.LocalVerifier.finishAlphabet
#check General.Compressed.Decoder.composed_no
#check General.Compressed.PortMachine.compose
#check General.Compressed.mixing_labels
#check General.Compressed.regularWiring
#check General.Compressed.LocalVerifier.regularize
#check General.Compressed.Wiring.regular
#check General.Compressed.Decoder.short_packs
#check General.Compressed.Wiring.compose
#check General.Compressed.fixed_depth
#check General.Compressed.stage_sound
#check General.Compressed.StageOuter.finish
#check General.Compressed.decoderSize_poly
#check General.Compressed.decoderSize_bounds_large_A
#check General.Compressed.OuterTest.finishList
#check General.Compressed.OnePassPlan.exists_plan
#check General.Compressed.OuterTest.compress
#check General.Compressed.Ingredients.verifier
#check General.Compressed.Ingredients.singleCopy
#check General.Compressed.DecoderData.ofProjection
#check General.Compressed.CircuitSource.source
#check General.Compressed.CircuitSource.ingredients
#check General.Compressed.FirstCircuit.build_spec
#check General.Compressed.WitnessData.singleCopy
#check General.Compressed.StarMachine.compile
#check General.Compressed.StarData.source
#check General.Compressed.SampledData.source
#check General.Compressed.Decoder.Star.perfect
#check General.Compressed.Decoder.Star.sound
#check General.Compressed.Decoder.project_at_rate
#check General.Compressed.LocalCircuit.padded_spec
#check General.Compressed.one_pass_source

open General.Compressed
#guard sourceG 2 0 == 0
#guard sourceG 2 26 == 2
#guard sourceG 2 27 == 3
private def oneEdge : Instance 1 := ⟨2,[⟨0,1,id⟩]⟩
#guard (runGraph 4 (⟨0,[]⟩ : Instance 0)).length == 15
#guard (runGraph 4 oneEdge).length == 365
#guard General.encG (back (makePacket 4 oneEdge)) == General.encG (runGraph 4 oneEdge)
#guard General.encG (back (assemble (makeTables 4 oneEdge))) == General.encG (runGraph 4 oneEdge)
#guard tuples [false,true] 2 == [[false,false],[false,true],[true,false],[true,true]]
#guard (layers 0 3).length == 1
#guard (layers 0 3).foldl advance (stage 0 (startLevel 0 3)) == stage 0 3
#guard canon (directKeys 1 1) == (stage 1 1).2
#guard allQueries (oneEdge.edges.map arcData,(stage 1 1).1) == keysOf (queries oneEdge 1)
#guard (productArcs 2 (1,oneEdge.edges.map arcData,tuples [false,true] 2)).map
  (fun e => e.2.2.map Prod.snd) == [tuples [false,true] 2]

-- The first two slots query the same location and both must be counted.
private def repeatedTest : ViewTest 1 :=
  ⟨2,3,(fun _ j => j / 2),fun _ _ x => x⟩
#guard repeatedTest.game.edges.length == 6
#guard repeatedTest.hits (fun i _ => i == 0) 0 (fun _ => true) == 2
#guard repeatedTest.available (fun _ w => w == [true])
#guard !repeatedTest.available (fun i _ => i == 0)
#guard ViewTest.repairWord [[false],[true]] (fun w => w == [true]) [false] == [true]
#guard ViewTest.repairWord [[false],[true]] (fun _ => true) [true] == [true]
#guard (rejectGame 2).edges.length == 4

#guard residue 7 3 [true,false,true] == 3
#guard fieldSize 1 1 == 13
#guard (repeatedTest.expand 5 (shorten 5)).game.edges.length == 30
#guard (repeatedTest.expand 5 (shorten 5)).query 0 11 == Nat.pair 1 1
#guard List.ofFn (shorten 5 (fun _ : Fin 1 => true) 4) == [true]
#guard List.ofFn (shorten 2 (fun _ : Fin 2 => true) 1) == [false,false]

private def sampleDecoder : Decoder 1 1 where
  locs := 2
  degree := 2
  coins := 3
  reads := 2
  route i d := (d,i)
  back z := z.1
  query z r s := z.2 + 2*r + 6*s
  answer _ _ _ x := x
  decode _ r x := if r == 2 then none else some x
  guess w := fun _ => w.getD 0 false
  block w d := fun _ => w.getD (d+1) false

#guard sampleDecoder.composed.tapes == 6
#guard sampleDecoder.composed.slots == 4
#guard sampleDecoder.composed.query 3 3 == Nat.pair 1 9
#guard sampleDecoder.accept 3 [true,true,true]
#guard !sampleDecoder.accept 3 [true,true,false]
#guard !sampleDecoder.accept 5 [true,true,true]

-- Duplicate queries stay distinct. The small rotation swaps the two tapes.
private def flipTape : Turn := fun z d => ((1-z.1,z.2),1-d)
#guard repeatedTest.occurrences 0 == [(0,0),(0,1),(1,0),(1,1)]
#guard repeatedTest.occurrences 2 == []
#guard (repeatedTest.spread 2 flipTape).query 0 3 == 4
#guard repeatedTest.incoming 2 flipTape 4 0 == (0,3)
#guard ViewTest.reversePort 2 flipTape (0,3) == 0
-- A loop at every base port reverses the word of return ports.
#guard powered 2 (fun z => z.2) 3 (4,2,1) == (2,4)
#guard powered 2 (fun z => z.2) 0 (4,2,0) == (2,0)
#guard List.ofFn (shortSlice 4 1 2 [false,true,true,true]) == [true,true,false,false]
#guard List.ofFn (shortSlice 3 2 0 [true,true,true]) == [false,false,false]

-- In F₇, 1 + 2² = 5. The low bits are written first. A two-bit cube
-- is too small for F₇, so the second example uses the identity branch.
#guard fieldWord 5 7 2 [true,false,true,false,false] == [true,false,true,false,false]
#guard fieldWord 2 7 2 [false,true] == [false,true]
#guard fieldWord 4 7 3 [true,true,false,false] == [false,false,true,false]
#guard fieldWord 0 7 0 [] == []
#guard List.ofFn (fieldBits 7 (fun _ : Fin 4 => true) 1) == [false,false,true,false]

#guard shortWord 0 []
#guard shortWord 0 [false,false]
#guard !shortWord 0 [true]
#guard shortWord 2 [true,true,false,false]
#guard !shortWord 2 [true,true,true,false]
#guard shortWord 20 [true,true,true]

open General.Compressed
private def nandExample : NandCode := (2,2,[(0,1)])
#guard NandCode.wires (NandCode.pad 10 nandExample) == 10
#guard NandCode.wires (NandCode.pad 1 nandExample) == 3
#guard (NandCode.pad 10 nandExample).1 == 2
#guard !(NandCode.output (NandCode.pad 10 nandExample) (fun _ => true))
#guard NandCode.output (NandCode.pad 10 nandExample) (fun i => decide (i.val = 0))
#guard (List.ofFn (modSampler 3 8 (by decide))).map Fin.val == [0,1,2,0,1,2,0,1]

private def testStar : StarGame 1 where
  coins := 3
  reads := 2
  positive := by decide
  bits := 2
  height := 1
  center p r := p.2 + r
  neighbor _ v s := v*2+s
  project i _ _ x := if i = 0 then some (fun _ => x 0) else none
  value _ _ _ x := some (fun _ => x 1)

private def testRow (i : ℕ) (x : Point) :=
  (testStar.decode (i,0) 0 (testStar.part x)).map List.ofFn

#guard testRow 0 [true,false,true,false] == some [false]
#guard testRow 0 [false,true,false,true] == some [true]
#guard testRow 0 [true,true,false,true] == none
#guard testRow 0 [true,true,true,false] == none
#guard testRow 1 [true,true,true,true] == none
#guard List.ofFn (StarGame.pack 7 2 2 (fun s j => decide (s.val = j.val))) ==
  [true,false,false,true,false,false,false]
#guard List.ofFn (StarGame.pack 3 2 0 (fun _ _ => true)) == [false,false,false]
#guard tagged (some (fun _ : Fin 0 => false)) == [true]
#guard tagged (k := 0) none == []
#guard Sampling.budget 4 3 == 768

private def copiesTest : NandCode :=
  NandCode.repeatCheck (5,4,[]) 1 2 1 2
#guard NandCode.wires copiesTest == 35
#guard NandCode.output copiesTest (fun i => decide (i.val ≥ 2))
#guard !(NandCode.output copiesTest (fun i => decide (i.val ≥ 1)))
#guard !(NandCode.output copiesTest (fun i => decide (i.val = 2 ∨ i.val = 3)))
#guard (testStar.visible 5).coins == 15
#guard (testStar.visible 5).reads == 2
#guard (testStar.visible 5).query (0,2) 8 1 == testStar.query (0,12) 2 1
#guard NandCode.pairAt 4 3 2 9 == (17,13)


-- Output bit zero reads the internal NAND result. The final two inputs
-- form the actual view. Earlier positions in the suffix are ignored.
private def exposed : NandCode :=
  NandCode.firstCheck nandExample 1 3 1 2 (fun _ _ => 2)
#guard exposed.1 == 5
#guard NandCode.wires exposed == 15
#guard NandCode.output exposed (fun i => decide (i.val = 0))
#guard !(NandCode.output exposed (fun _ => false))
#guard !(NandCode.output exposed (fun _ => true))
#guard !(NandCode.output (NandCode.repeatCheck exposed 1 3 2 1) (fun i => decide (i.val = 0)))
#guard NandCode.output (NandCode.repeatCheck exposed 1 3 2 1) (fun i => decide (i.val < 3))
#guard NandCode.offset 3 1 4 0 == 12
#guard NandCode.offset 2 2 3 1 == 14
#guard NandCode.output (NandCode.firstCheck (1,0,[]) 1 2 3 1 (fun _ _ => 0))
  (fun i => decide (i.val = 0 ∨ i.val = 8))
#guard !(NandCode.output (NandCode.firstCheck (1,0,[]) 1 2 3 1 (fun _ _ => 0))
  (fun i => decide (i.val = 8)))


#check General.Compressed.ViewProgram.first
#check General.Compressed.LineTest.Nodes.robust
#check General.Compressed.LineTest.Nodes.complete

section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def testVal (x : ℕ) : ZMod 5 := if x = 0 then 2 else 1
#guard ClauseField.term testVal [] == 1
#guard ClauseField.term testVal [(0,true),(0,false)] == 2
#guard ClauseField.term testVal [(0,true),(1,true)] == 0
#guard ClauseField.term (fun _ => (0 : ZMod 5)) [(0,false)] == 0
private def tape : LineTest.Tape (ZMod 5) 1 := (fun _ => 0, fun _ => 3, fun _ => 1)
#guard LineTest.patch (fun _ t => fun _ => t) id tape 0 2 0 == 0
#guard LineTest.patch (fun _ t => fun _ => t) id tape 2 1 0 == 0
#guard LineTest.patch (fun _ t => fun _ => t) id tape 1 4 0 == 3
end


#check General.Compressed.ClauseField.grid_certificate

#check General.Compressed.ClauseField.gridNodes
#guard ClauseField.dim 4 == 3
#guard ClauseField.side 31 == 4
#guard ClauseField.dim 31 == 3
#guard ClauseField.proofDegree 2 3 == 136
#guard ClauseField.errorDegree 2 3 == 2472
private def idxTest : Cslib.Logic.PL.CNF ℕ := [[(9999,true)],[],[(9999,false)]]
private theorem gridFit : ClauseField.Layout idxTest 2 2 := ⟨by decide,by decide,by decide⟩
#guard ClauseField.label idxTest (gridFit.addr 9999) == some 9999
#guard ClauseField.entry idxTest (fun _ : Fin 2 => (1 : Fin 2)) == none
#guard ClauseField.entry idxTest (fun _ : Fin 2 => (0 : Fin 2)) == some [(9999,true)]

#check General.Compressed.ClauseField.scalarNodes
#guard ClauseField.rows 0 4 == 65536

#check General.Compressed.ClauseField.scalar_outer
section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
#guard (LineTest.moving (ZMod 3) 0).card == 0
#guard (LineTest.moving (ZMod 3) 1).card == 6
#guard (LineTest.moving (ZMod 3) 2).card == 72
end

#check General.Compressed.ClauseField.scalarTest
#check General.Compressed.LineTest.weak_johnson

section
open ClauseField
#guard ClauseField.width 3 == 27
#guard tapesN 3 2 == 729
#guard (digits 3 2 (fun i => if i.val = 0 then 1 else 2)).val == 7
#guard (slotIndex 3 2 (1,2)).val == 5
#guard value 3 0 0 [] == 0
#guard value 3 0 0 [false,false,false] == 0
#guard value 3 0 0 [false,true,true] == 1
#guard value 3 0 0 [false,false,true] == 2
private def sampleWord := List.ofFn (ClauseField.pack (q := 7) (fun t z => t + z))
#guard value 7 5 6 sampleWord == 4
#guard readRow 7 1 2 12 sampleWord == ClauseField.output 7 3
#guard readRow 7 1 2 13 sampleWord == ClauseField.output 7 4
#guard readRow 7 1 2 14 sampleWord == List.replicate 343 false
end

-- Two contradictory replies to the same position score exactly one hit.
private def doubleRead : BitTable (Fin 1) (Fin 2) (Fin 1) Bool Unit 1 1 2 1 where
  tape := Equiv.refl _
  slot := Equiv.refl _
  point := Equiv.refl _
  ask _ _ := 0
  ok _ _ := True
  reply j _ := decide (j.val = 0)
  pack _ _ := false
  unpack _ := ()
  enc b _ := b
  dec w := w 0
  view_id _ := rfl
  symbol_id _ := rfl
#guard doubleRead.test.hits (fun _ _ => false) 0 (fun _ => false) == 1
#guard doubleRead.test.hits (fun _ _ => true) 0 (fun _ => false) == 1

#check General.Compressed.LineTest.pencil_transfer

#check General.Compressed.Residues.fits_iff
#check General.Compressed.ClauseField.accept_time
#check General.Compressed.LineTest.dense_anchors

#guard Residues.inverse 2 0 == 0
#guard Residues.inverse 2 1 == 1
#guard Residues.inverse 7 9 == 4
#guard Residues.sub 7 1 17 == 5
#guard Residues.total 7 0 id == 0
#guard Residues.product 7 0 id == 1
#guard Residues.fits 5 0 (fun x => 5*x+2)
#guard Residues.fits 7 2 (fun x => x*x + 3*x + 1)
#guard !(Residues.fits 7 1 (fun x => x*x + 3*x + 1))
#guard !(Residues.fits 7 2 (fun x => if x = 6 then 1 else 0))
#guard Residues.grid 7 2 2 id (fun i => if i = 0 then 3 else 4) == 4
#guard ClauseField.widthOK [[(999,true)],[]]
#guard !(ClauseField.widthOK [[(0,true),(0,false),(0,true),(0,false)]])
#guard ClauseField.degrees 7 2 1 1 sampleWord
#guard !(ClauseField.degrees 7 2 1 1 (List.ofFn (ClauseField.pack (q := 7) (fun _ z => z*z))))
#guard !(ClauseField.degrees 7 2 1 1 (List.ofFn (ClauseField.pack (q := 7) (fun t _ => t^5))))

#check General.Compressed.ClauseField.scalar_accept_time
#guard ClauseField.flag idxTest 1 == 1
#guard ClauseField.flag idxTest 3 == 0
#guard ClauseField.slope idxTest 0 1 == 0
#guard ClauseField.offsetValue 7 idxTest 0 0 == 6
#guard ClauseField.offsetValue 7 idxTest 0 2 == 0
#guard ClauseField.offsetValue 7 idxTest 1 0 == 1
#guard ClauseField.addrValue 2 2 4 idxTest 0 0 0 == 0
#guard ClauseField.pointArg 3 1 (6*81+23) 0 == 2
#guard ClauseField.lhs 7 1 (fun _ => 1) (fun _ => 0) (fun i => i+1) == 6
#guard ClauseField.rhs 7 2 1 (fun _ => 3) (fun i => i+1) == 3

#check General.Compressed.ClauseField.scalar_query_time
#check General.Compressed.ClauseField.uniformOuter
#guard ClauseField.number 3 0 (fun _ => 42) == 0
#guard ClauseField.number 3 3 (fun i => i + 3) == 21
#guard ClauseField.shift 3 2 (6*81+5*9+7) 0 2 == 4
#guard ClauseField.shift 3 2 (6*81+5*9+7) 1 2 == 5
#guard ClauseField.number 3 2 (fun c => ClauseField.shift 3 2 (6*81+5*9+7) c 2) == 7
#guard Residues.interp 7 4 (fun i => i*i*i) 5 == 6
#guard Residues.product 7 4 (fun j => Residues.sub 7 5 j) == 1

#check General.Compressed.LineTest.anchor_agreement
#check General.Compressed.LineTest.geometric_of_repair
#check General.Compressed.ClauseField.repairedOuter
#guard 8*2^10*(20*2)^17 ≤ (2:ℕ)^(16+(5+48*2))
#guard 800*2^2 ≤ (2:ℕ)^48

#check General.Compressed.ClauseField.scalarProgram
#check General.Compressed.ClauseField.scalar_program
private def lookupTrial (xs : Point) (f : ℕ → Bool) :=
  let gs := NandCode.lookup xs.length 0 f xs.length
  NandCode.wire (gs.foldl NandCode.step xs) (xs.length+gs.length-1)
#guard lookupTrial [false,true,true] (fun i => decide (i = 1))
#guard !(lookupTrial [true,false,true] (fun i => decide (i = 2)))
#guard lookupTrial [false,false,false] (fun i => decide (i = 3))
#guard (NandCode.lookup 8 2 (fun _ => false) 6).length == 21
#guard ClauseField.addr 5 1 11 0 == 100
#guard ClauseField.entryBit 2 257 1 1
#guard !(ClauseField.entryBit 2 257 1 2)
#guard ClauseField.entryBit 2 3 0 0
#guard NandCode.wires (ClauseField.answerCode (8,0,[]) 2 1 1 3) == 440

#check General.Compressed.LineTest.low_error
#check General.Compressed.LineTest.all_lines_code
#guard LineTest.weight (0 : Fin 3 →₀ ℕ) == 0

#check General.Compressed.ClauseField.rowsOuter
#check General.Compressed.LineTest.plane_average
#check General.Compressed.LineTest.local_to_plane
#guard 128*(2^10+2)^3*(20*2)^5 ≤ (2:ℕ)^(16+(5+48*2))
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
#guard LineTest.onPlane (F := ZMod 5) (n := 1) (fun _ => 1, fun _ => 2, fun _ => 3) (4,2) 0 == 0

#check General.Compressed.LineTest.rows_of_bivariate
#check General.Compressed.LineTest.resolve_line
#guard LineTest.onPlane (F := ZMod 5) (n := 1) (fun _ => 2, fun _ => 1, fun _ => 2) (4,3) 0 == 2

#check General.Compressed.ClauseField.primeOuter
#check General.Compressed.NandCode.layer_wire
#check General.Compressed.NandCode.layer_time
private def testLayer := NandCode.layer 6 3 0 (fun i => 3+i) (fun a b => (a+b)%3) 3
private def hotResult (input : Point) :=
  let xs := testLayer.foldl NandCode.step (input ++ [false,false,true])
  (List.range 3).map fun i => xs.getD (NandCode.outlet 6 3 i) false
#guard testLayer.length == 144
#guard hotResult [false,true,true] == [true,false,false]
#guard hotResult [false,false,false] == [false,false,true]
#guard hotResult [false,false,true] == [false,true,false]

#check General.Compressed.LineTest.bi_of_roots
#check General.Compressed.LineTest.branch_line
#check General.Compressed.LineTest.select_index
#check General.Compressed.NandCode.interp_wire
#check General.Compressed.NandCode.interp_time
private def interpolationExample (x : ℕ) :=
  let gs := NandCode.scan 9 3 0 (fun j => 3*j)
    (NandCode.addTerm 3 (fun j => Residues.basis 3 2 j x)) 2
  let xs := gs.foldl NandCode.step [false,true,true,false,false,true,false,false,false]
  (List.range 3).map fun i => xs.getD (NandCode.reg 9 3 2 i) false
#guard NandCode.cursor 9 3 2 == 306
#guard interpolationExample 0 == [false,true,false]
#guard interpolationExample 1 == [false,false,true]
#guard interpolationExample 2 == [true,false,false]
#guard LineTest.through ((2,4) : ZMod 5 × ZMod 5) 3 4 == (4,0)

#check General.Compressed.ClauseField.prime_test
#check General.Compressed.ClauseField.scalar_sound
#check General.Compressed.ClauseField.verifiedOuter
#check General.Compressed.ClauseField.verifiedProgram
#guard 384*(2^10+2)^4*(20*2)^4 ≤ (2:ℕ)^77
#guard (5+128*2:ℕ) == 261

#check General.Compressed.ClauseField.verifiedScan
#check General.Compressed.NandCode.sentinel_output
private def testSentinel (xs : Point) :=
  let net := NandCode.sentinel xs.length 2 0 (fun _ => 0) (fun _ _ b => b) 1
  (net.2.2.foldl NandCode.step xs).getD net.2.1 false
#guard testSentinel [false,false,true]
#guard testSentinel [false,false,false]
#guard testSentinel [false,false]
#guard !(testSentinel [false,true,true])
#guard testSentinel [true,true,false]
#guard ClauseField.answerPower 261 3920 == 19050

#check General.Compressed.ClauseField.Scan.addr_ok
#check General.Compressed.ClauseField.Scan.step_ok
#check General.Compressed.ClauseField.Scan.phases
#check General.Compressed.ClauseField.Scan.residual_run
#check General.Compressed.ClauseField.Scan.degree_run
#check General.Compressed.ClauseField.Scan.Data.length_le
#check General.Compressed.ClauseField.Scan.Data.data_pass
#check General.Compressed.ClauseField.Scan.Data.degrees_pass
#check General.Compressed.ClauseField.Scan.Data.residual_pass
#check General.Compressed.ClauseField.Scan.fits
#check General.Compressed.ClauseField.Scan.config_spec

private def scanToy : ClauseField.Scan.Data :=
  ⟨5,1,0,1,1,fun _ => 1,fun _ => 0,fun _ => 0⟩
private def scanTest (ok : Bool) (bits : Point) :=
  ClauseField.Scan.stream scanToy.cell scanToy.ops bits
    (ClauseField.Scan.initial 5 1 ok) 5 scanToy.length
#guard scanToy.length == 77
#guard scanTest true (List.replicate 125 false) == 0
#guard scanTest false (List.replicate 125 false) == 5
#guard scanTest true [false,true] == 5
#guard scanTest true (List.replicate 86 false ++ [true]) == 5
#guard scanTest true [true,true] == 0

#check General.Compressed.ClauseField.Scan.Uniform.addr_time
#check General.Compressed.ClauseField.Scan.Uniform.step_time
#check General.Compressed.ClauseField.Scan.config_time
#check General.Compressed.ClauseField.Scan.ready_time
#check General.Compressed.ClauseField.acceptance
#check General.Compressed.ClauseField.verifiedView
#check General.Compressed.ClauseField.verifiedFirst
#check General.Compressed.LineTest.common_list
#check General.Compressed.LineTest.decode_mass
#check General.Compressed.ClauseField.toBool_ok
#check General.Compressed.ClauseField.Layout.extract_ok
#check General.Compressed.ClauseField.Layout.residual_at_inputs
#check General.Compressed.LineTest.Forced.extra
#check General.Compressed.ClauseField.Layout.identity_bits

#guard ClauseField.toBool (F := ZMod 5) (fun _ => 1) 3
#guard !(ClauseField.toBool (F := ZMod 5) (fun _ => 2) 3)
#guard (LineTest.entry (none : Option Bool)).card == 0
#guard (LineTest.entry (some false)).card == 1

#check General.Compressed.ClauseField.Layout.decoder_sound
#check General.Compressed.ClauseField.Layout.encode_solution
#check General.Compressed.ClauseField.Layout.decoder_complete
#check General.Compressed.ClauseField.node_space
#check General.Compressed.ClauseField.scalar_decoder
#check General.Compressed.NandCode.mentions
#check General.Compressed.NandCode.formula_width
#check General.Compressed.NandCode.constraints_iff
#check General.Compressed.NandCode.formula_forward
#check General.Compressed.NandCode.formula_backward
#check General.Compressed.NandCode.formula_time
#check General.Compressed.NandCode.formula_counts
#check General.Compressed.NandCode.formula_layout
#check General.Compressed.ClauseField.inner_log
#check General.Compressed.ClauseField.inner_grid
#check General.Compressed.ClauseField.inner_symbol
#check General.Compressed.ClauseField.inner_budget

private def satGate (a b z : Bool) :=
  Cslib.Logic.PL.CNF.eval (fun i => if i = 0 then a else if i = 1 then b else z)
    (NandCode.formula (2,2,[(0,1)]))
#guard satGate false false true
#guard satGate false true true
#guard satGate true false true
#guard !(satGate true true true)
#guard !(satGate true true false)
#guard !(satGate false true false)
#guard (NandCode.formula (2,2,[(0,1)])).length == 6
#guard (NandCode.formula (2,2,[(0,1)])).vars.length == 12
#guard (NandCode.formula (3,1,[])).length == 4
#guard Cslib.Logic.PL.CNF.eval (fun i => decide (i = 1)) (NandCode.formula (3,1,[]))

#check General.Compressed.ClauseField.usable_time
#check General.Compressed.ClauseField.usable_yes
#check General.Compressed.ClauseField.Layout.local_equation
#check General.Compressed.ClauseField.forced_local
#check General.Compressed.ClauseField.local_padding
#check General.Compressed.ClauseField.checkMachine
#check General.Compressed.ClauseField.reject_sound
#check General.Compressed.ClauseField.BlockDecoder.ingredients
#check General.Compressed.ClauseField.BlockDecoder.source
#check General.Compressed.ClauseField.BlockPlan.positive
#check General.Compressed.ClauseField.BlockPlan.coins_time
#check General.Compressed.ClauseField.BlockPlan.reads_time
#check General.Compressed.ClauseField.BlockPlan.block_time
#check General.Compressed.ClauseField.BlockPlan.bits_time
#check General.Compressed.ClauseField.BlockPlan.instance_time
#check General.Compressed.NandCode.Witness.requested
#check General.Compressed.NandCode.Witness.accept_inputs
#check General.Compressed.NandCode.Witness.recover_view
#check General.Compressed.Decoder.project_of_blocks

#guard ClauseField.usable []
#guard !(ClauseField.usable [[]])
#guard ClauseField.usable [[(0,true)],[(0,false)]]
#guard !(ClauseField.usable [[(0,true),(0,false),(1,true),(2,false)]])
#guard NandCode.request 4 3 2 ⟨0,by decide⟩ == 24
#guard NandCode.request 4 3 2 ⟨3,by decide⟩ == 27
#guard List.ofFn (NandCode.extendBits 5 (fun j : Fin 3 => decide (j.val = 1))) ==
  [false,true,false,false,false]

#check General.Compressed.ClauseField.BlockInput.Valid.node_eq
#check General.Compressed.ClauseField.BlockInput.Valid.ask_eq
#check General.Compressed.ClauseField.BlockInput.Valid.decode_eq
#check General.Compressed.ClauseField.BlockInput.Valid.read_eq
#check General.Compressed.ClauseField.BlockInput.store_eq
#check General.Compressed.ClauseField.BlockInput.Valid.count_le
#check General.Compressed.ClauseField.BlockInput.Valid.sound
#check General.Compressed.ClauseField.BlockInput.Valid.complete

#guard (General.Compressed.ClauseField.BlockInput.mk [] 2 3 19 7 4 5).size == 10
#guard (General.Compressed.ClauseField.BlockInput.mk [] 2 3 19 7 4 5).slots == 133

#check General.Compressed.ClauseField.BlockInput.Uniform.ask_time
#check General.Compressed.ClauseField.BlockInput.Uniform.read_time
#check General.Compressed.ClauseField.BlockInput.Uniform.check_time
#check General.Compressed.ClauseField.BlockInput.compareGuess_eq
#check General.Compressed.ClauseField.BlockPlan.uniform
#check General.Compressed.ClauseField.BlockPlan.valid
#check General.Compressed.ClauseField.BlockPlan.fit
#check General.Compressed.ClauseField.BlockPlan.inner
#check General.Compressed.ClauseField.BlockPlan.machine

#guard General.Compressed.ClauseField.value 3 0 0 [false,false,false] == 0
#guard General.Compressed.ClauseField.value 3 0 0 [true,true,false] == 0
#guard General.Compressed.ClauseField.value 3 0 0 [false,true,true] == 1

#check General.Compressed.ClauseField.BlockPlan.projects_yes
#check General.Compressed.ClauseField.BlockPlan.projects_no
#check General.Compressed.ClauseField.BlockPlan.installed_eq
#check General.Compressed.ClauseField.BlockPlan.yes
#check General.Compressed.ClauseField.BlockPlan.no
#check General.Compressed.ClauseField.BlockPlan.decoder
#check General.Compressed.ClauseField.BlockPlan.singleCopy
#check General.Compressed.growing_hardness
#check General.Compressed.subroot_approx_implies_P_eq_NP
#check General.Compressed.cost_iff_vertexMax
#check General.Compressed.optimum_exact
#check General.Compressed.exact_iff_vertexOpt
#check General.Compressed.minmax_hardness
#check General.Compressed.minmax_approx_implies_P_eq_NP



#check General.Compressed.minmaxGap
#check General.Compressed.minmax_reduction
#check General.Compressed.minmax_promise_npHard


