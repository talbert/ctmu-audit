% Finite models for four passages from Curt Jaimungal's interview with
% Chris Langan (YouTube N-bRM1kYuNA). No external packages required.
%
% Run all checks and print the results
%   swipl -q -s ctmu.pl -g demo -t halt
% To explore, start swipl -s ctmu.pl and try the queries marked ?- below.
% Each model assigns explicit yes/no values. None of these tests treats a
% missing database fact as evidence that a metaphysical claim is false.

% 32:40–33:00, 34:06–34:21, 38:16–38:35
% A small planning interpretation of telic recursion. Hunger sets the goal.
% Resources change the available moves. The two-action horizon, actions,
% and effort costs are our choices, not claims made in the interview.
% Supply the resource state and a nonnegative integer step count as inputs.
% ?- meal(stocked, Plan, Cost).
% ?- meal(empty, Plan, Cost).
% ?- route(stocked, 2, hungry, fed, Plan, Cost).
pantry(stocked).
pantry(empty).

% step(Pantry, From, Action, To, Effort).
step(stocked, hungry, open_pantry, kitchen, 1).
step(stocked, kitchen, eat_at_home, fed, 1).
step(_, hungry, walk_to_cafe, cafe, 3).
step(_, cafe, order_and_eat, fed, 2).

% Work back from the goal, returning actions in execution order.
route(_, 0, State, State, [], 0).
route(Pantry, N, From, To, Plan, Cost) :-
    N > 0,
    M is N - 1,
    step(Pantry, Via, Last, To, Effort),
    route(Pantry, M, From, Via, Before, EarlierCost),
    add_last(Before, Last, Plan),
    Cost is EarlierCost + Effort.

add_last([], X, [X]).
add_last([H|T], X, [H|Result]) :- add_last(T, X, Result).

% setof sorts cost-plan pairs by cost first. Ties use Prolog term order.
meal(Pantry, Plan, Cost) :-
    pantry(Pantry),
    setof(C-P, route(Pantry, 2, hungry, fed, P, C), [Cost-Plan|_]).

truth(no).
truth(yes).

implies(no, no).
implies(no, yes).
implies(yes, yes).

either(no, no, no).
either(no, yes, yes).
either(yes, no, yes).
either(yes, yes, yes).

% 25:39–25:53 and 1:03:35–1:03:55
% The three candidates are active (real), inactive (real) and outsider.
% Only the active candidate influences reality. Vary whether each explains
% reality as a whole. Grant the extra rule that explanations influence it.
candidate(Inside, Affects, Explains) :-
    truth(Explains),
    implies(Affects, Inside),
    implies(Explains, Affects).

% ?- closed_world(Assignment, InternalExplanation).
% ?- closed_world(Assignment, no).
closed_world(explains(Active, Inactive, Outsider), InternalExplanation) :-
    candidate(yes, yes, Active),
    candidate(yes, no, Inactive),
    candidate(no, no, Outsider),
    either(Active, Inactive, InternalExplanation).

% 21:37–21:59
% Vary the two causal arrows between distinct events A and B.
% Correspondence means there is a causal arrow in at least one direction.
% ?- asymmetric_witness(AB, BA).
asymmetric_witness(AB, BA) :-
    truth(AB), truth(BA),
    either(AB, BA, yes),
    either(BA, AB, yes),
    AB \= BA.

% 3:18:21–3:19:22
% Fix a single quantum. Require that quanta are syntactors and syntactors
% recognize input. Toggle the additional premise that a recognizing
% syntactor is conscious in Langan's generic sense.
% ?- quantum_world(Rule, Conscious).
% ?- quantum_world(Rule, no).
recognition_rule(omit, _, _).
recognition_rule(require, Recognizes, Conscious) :-
    implies(Recognizes, Conscious).

quantum_world(Rule, Conscious) :-
    truth(Syntactor), truth(Recognizes), truth(Conscious),
    implies(yes, Syntactor),
    implies(Syntactor, Recognizes),
    recognition_rule(Rule, Recognizes, Conscious).

% Regression tests also check that the premises have satisfying models.
check :-
    findall(C-P, route(stocked, 2, hungry, fed, P, C),
            [2-[open_pantry,eat_at_home], 5-[walk_to_cafe,order_and_eat]]),
    findall(S-C-P, meal(S,P,C),
            [stocked-2-[open_pantry,eat_at_home], empty-5-[walk_to_cafe,order_and_eat]]),
    findall(W-I, closed_world(W, I),
            [explains(no,no,no)-no, explains(yes,no,no)-yes]),
    findall(A-B, asymmetric_witness(A, B), [no-yes, yes-no]),
    findall(C, quantum_world(omit, C), [no, yes]),
    findall(C, quantum_world(require, C), [yes]).

demo :-
    check,
    writeln('Same goal, different resources'),
    forall(meal(S,Plan,Cost),
           format('  Pantry ~w. Plan ~w. Effort ~w.~n', [S,Plan,Cost])),
    writeln('Closure and the extra rule that explanations exert influence'),
    forall(closed_world(explains(A,I,O), Result),
           format('  Active ~w, inactive ~w, outsider ~w. Internal explanation? ~w~n',
                  [A,I,O,Result])),
    writeln('Symmetric connection with one-way causation'),
    forall(asymmetric_witness(AB,BA),
           format('  A causes B? ~w. B causes A? ~w.~n', [AB,BA])),
    writeln('Is a recognizing quantum conscious?'),
    forall(quantum_world(Rule,C),
           format('  ~w the extra rule. Conscious? ~w.~n', [Rule,C])).
