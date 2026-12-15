import type { BookPart } from '../types';

export const part4: BookPart = {
  number: 4,
  title: 'Tilings that move',
  intro: 'Tiles can become cells in a world of simple rules. This part follows cellular automata, waves and walkers across different tilings, then explores how tiles can flex, morph and rearrange.',
  chapters: [
    {
      id: '4.0',
      title: 'Who are my neighbours?',
      upcomingNote: 'Which tiles count as neighbours: those that share an edge, a corner, or both?',
    },
    {
      id: '4.1',
      title: 'Game of Life',
      upcomingNote: 'What changes when Conway’s Game of Life is played on triangles instead of squares?',
    },
    {
      id: '4.2',
      title: 'Rules for uneven neighbourhoods',
      upcomingNote: 'How should a rule behave when some tiles have three neighbours and others have more?',
    },
    {
      id: '4.3',
      title: "Langton's Ant",
      upcomingNote: 'Can a simple turning rule produce a complicated walk across different tilings?',
    },
    {
      id: '4.4',
      title: 'Waves and reaction-diffusion',
      upcomingNote: 'How do waves spread when each tile passes its value to its neighbours?',
    },
    {
      id: '4.5',
      title: 'Three colours for Penrose',
      upcomingNote: 'What patterns emerge when a Penrose tiling is coloured with three colours?',
    },
    {
      id: '4.6',
      title: 'Morphing into the dual',
      upcomingNote: 'What shape appears when you join the centres of neighbouring tiles?',
    },
    {
      id: '4.7',
      title: 'Hinged tilings',
      upcomingNote: 'How far can a tiling flex at its corners before its pieces stop fitting?',
    },
    {
      id: '4.8',
      title: 'The endless zoom',
      upcomingNote: 'What detail appears as you zoom deeper into a Penrose pattern?',
    },
    {
      id: '4.9',
      title: 'Turning and colour waves',
      upcomingNote: 'What patterns emerge when each tile turns and changes colour in a wave?',
    },
    {
      id: '4.10',
      title: 'Random tilings',
      upcomingNote: 'What new patterns appear when local tile arrangements change while their neighbours still match?',
    },
  ],
};
